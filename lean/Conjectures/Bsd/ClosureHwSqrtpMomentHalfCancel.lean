import Mathlib
import Conjectures.Bsd.ClosureHwPairBoolBtSplit
import Conjectures.Bsd.ClosureHwSqrtpSourceGap
import Conjectures.Bsd.ClosureHwMomentPositionCover
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Cancellation attempt between the sqrt p reward
coefficient and moment (1 / 2).  The cover factors
as moment (-1 / 2) times moment (1 / 2); the
positive position sum is (1 + exp (-gap)) times
the false-slot sum, while in the negative position
sum the true-slot decay exactly cancels the
position shift, giving twice the false-slot sum.
The coefficient is sqrt p times a factor without
sqrt p in the numerator, and coefficient times
cover is priced by sqrt p moment (-1 / 2) times
moment (1 / 2).  The ratio of the position sums
still carries p exp (x_j) for a reference slot, so
cancellation needs a normalization of x: under
x <= 0 the sqrt p disappears entirely.  Without
normalization sqrt p remains and uniform Budgets
is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwSqrtpMomentHalfCancelAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwSqrtpMomentHalfCancelAux

open ClosureHwSqrtpMomentHalfCancelAux in
theorem Conjectures.Bsd.ClosureHwSqrtpMomentHalfCancel :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ C : ℝ, 0 < C → L.cover = L.moment (-1 / 2) * L.moment (1 / 2) ∧ L.moment (1 / 2) = (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) = (1 + Real.exp (-L.ret.gap)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp ((L.slot (i, false)).x / 2)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) = 2 * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (-(L.slot (i, false)).x / 2)) ∧ L.moment (-1 / 2) ≤ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤ 3 * L.moment (-1 / 2) ∧ 0 ≤ L.moment (1 / 2) ∧ 0 ≤ L.moment (-1 / 2) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) = Real.sqrt (L.ret.p.val : ℝ) * (2 * C / Real.sqrt (L.ret.p.val : ℝ) + 4 * C / Real.log 2) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * L.cover ≤ 538 / 69 * C * (Real.sqrt (L.ret.p.val : ℝ) * L.moment (-1 / 2)) * L.moment (1 / 2) ∧ (∀ j : I, (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (L.ret.p.val : ℝ) * Real.exp ((L.slot (j, false)).x) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ∧ ((1 + Real.exp (-L.ret.gap)) / 2) * (Real.exp ((L.slot (j, false)).x) / (L.ret.p.val : ℝ)) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2))) ∧ ((∀ i : I, (L.slot (i, false)).x ≤ 0) → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2))) ∧ ((∀ i : I, 0 ≤ (L.slot (i, false)).x) → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤ 2 * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp ((L.slot (i, false)).x / 2)))) := by
  intro I E _ _ S L hL C hC
  set e : ℝ := Real.exp (-L.ret.gap / 2) with hedef
  have he_pos : (0 : ℝ) < e := by
    rw [hedef]
    exact Real.exp_pos _
  have hp2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
    have h := L.ret.p.2.two_le
    exact_mod_cast h
  have hp_pos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    linarith only [hp2]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  have hlog2_pos : (0 : ℝ) < Real.log 2 :=
    Real.log_pos (by norm_num)
  have hpair : ∀ i : I,
      (L.slot (i, true)).x = (L.slot (i, false)).x - L.ret.gap ∧
      (L.slot (i, true)).ℓ = (L.slot (i, false)).ℓ ∧
      (L.slot (i, true)).m = (L.slot (i, false)).m * e ∧
      (L.slot (i, true)).b = (L.slot (i, false)).b :=
    fun i => by
      have h := (Conjectures.Bsd.ClosureHwPairBoolBtSplit
        L hL 1 one_pos).1 i
      rw [← hedef] at h
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hw_nonneg : ∀ i : I, (0 : ℝ) ≤
      (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
        (L.slot (i, false)).m :=
    fun i => mul_nonneg (mul_nonneg (L.slot (i, false)).pos.le
      (strip_b_pos _).le) (L.slot (i, false)).weight.le
  have hcover_eq : L.cover =
      L.moment (-1 / 2) * L.moment (1 / 2) := rfl
  have hmom_half : L.moment (1 / 2) =
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp ((L.slot j).x / 2) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).1
  have hPP : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp ((L.slot j).x / 2)) =
      (1 + Real.exp (-L.ret.gap)) *
        ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    obtain ⟨hx, hℓ, hm, hb⟩ := hpair i
    have hexp : Real.exp (((L.slot (i, false)).x -
          L.ret.gap) / 2) =
        Real.exp ((L.slot (i, false)).x / 2) * e := by
      rw [hedef, ← Real.exp_add]
      congr 1
      ring
    have he_sq : e * e = Real.exp (-L.ret.gap) := by
      rw [hedef, ← Real.exp_add]
      congr 1
      ring
    rw [hx, hℓ, hm, hb, hexp]
    have heq : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          ((L.slot (i, false)).m * e) *
          (Real.exp ((L.slot (i, false)).x / 2) * e) =
        Real.exp (-L.ret.gap) *
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp ((L.slot (i, false)).x / 2)) := by
      have h := congrArg (fun y => y *
        ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2))) he_sq
      linarith only [h]
    rw [heq]
    ring
  have hPM : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2)) =
      2 * ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
        (L.slot (i, false)).m *
        Real.exp (-(L.slot (i, false)).x / 2) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    obtain ⟨hx, hℓ, hm, hb⟩ := hpair i
    have hexp : Real.exp (-((L.slot (i, false)).x -
          L.ret.gap) / 2) =
        Real.exp (-(L.slot (i, false)).x / 2) *
          Real.exp (L.ret.gap / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he_inv : e * Real.exp (L.ret.gap / 2) = 1 := by
      rw [hedef, ← Real.exp_add]
      have heq : -L.ret.gap / 2 + L.ret.gap / 2 = 0 := by ring
      rw [heq, Real.exp_zero]
    rw [hx, hℓ, hm, hb, hexp]
    have heq : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          ((L.slot (i, false)).m * e) *
          (Real.exp (-(L.slot (i, false)).x / 2) *
            Real.exp (L.ret.gap / 2)) =
        (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp (-(L.slot (i, false)).x / 2) := by
      have h := congrArg (fun y => y *
        ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp (-(L.slot (i, false)).x / 2))) he_inv
      simp only [one_mul] at h
      linarith only [h]
    rw [heq]
    ring
  have hpos_cover := Conjectures.Bsd.ClosureHwMomentPositionCover.2
    L (-1 / 2) (by norm_num) (by norm_num)
  have hsum_eq : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m * Real.exp ((-1 / 2) * (L.slot j).x)) =
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    ring
  have hmom_neg_le : L.moment (-1 / 2) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2) := by
    rw [← hsum_eq]
    exact hpos_cover.1
  have hPM_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
        (L.slot j).m * Real.exp (-(L.slot j).x / 2)) ≤
      3 * L.moment (-1 / 2) := by
    rw [← hsum_eq]
    exact hpos_cover.2.1
  have hPP_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp ((L.slot j).x / 2) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
  have hPM_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
  have hmom_half_nonneg : (0 : ℝ) ≤ L.moment (1 / 2) := by
    rw [hmom_half]
    exact hPP_nonneg
  have hmom_neg_nonneg : (0 : ℝ) ≤ L.moment (-1 / 2) := by
    linarith only [hPM_nonneg, hPM_le]
  have hcoef_factor : (2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) =
      Real.sqrt (L.ret.p.val : ℝ) *
        (2 * C / Real.sqrt (L.ret.p.val : ℝ) +
          4 * C / Real.log 2) := by
    field_simp [hsqrt_pos.ne', hlog2_pos.ne']
  have hcoef_cover : (2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * L.cover ≤
      538 / 69 * C * (Real.sqrt (L.ret.p.val : ℝ) *
        L.moment (-1 / 2)) * L.moment (1 / 2) := by
    have hcoef_hi := (Conjectures.Bsd.ClosureHwSqrtpSourceGap
      L hL C hC).2.2.2.2.2.2.2.2.2.1
    have hprod_nonneg : (0 : ℝ) ≤
        L.moment (-1 / 2) * L.moment (1 / 2) :=
      mul_nonneg hmom_neg_nonneg hmom_half_nonneg
    have h := mul_le_mul_of_nonneg_right hcoef_hi hprod_nonneg
    have heq : 538 / 69 * (C * Real.sqrt (L.ret.p.val : ℝ)) *
          (L.moment (-1 / 2) * L.moment (1 / 2)) =
        538 / 69 * C * (Real.sqrt (L.ret.p.val : ℝ) *
          L.moment (-1 / 2)) * L.moment (1 / 2) := by ring
    rw [hcover_eq]
    linarith only [h, heq]
  have hspan : ∀ i j : I,
      Real.exp ((L.slot (i, false)).x -
        (L.slot (j, false)).x) ≤ (L.ret.p.val : ℝ) := by
    intro i j
    have h := ((Conjectures.Bsd.ClosureHwSqrtpSourceGap
      L hL C hC).2.2.2.2.2.2.2.2.2.2.2.2 i j).1
    have hsq : Real.exp ((L.slot (i, false)).x -
          (L.slot (j, false)).x) =
        Real.exp (((L.slot (i, false)).x -
          (L.slot (j, false)).x) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp
      ring
    rw [hsq]
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    rwa [Real.sq_sqrt hp_pos.le] at h2
  have hratio : ∀ j : I,
      (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (L.ret.p.val : ℝ) *
          Real.exp ((L.slot (j, false)).x) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
            Real.exp (-(L.slot j').x / 2)) ∧
      ((1 + Real.exp (-L.ret.gap)) / 2) *
          (Real.exp ((L.slot (j, false)).x) /
            (L.ret.p.val : ℝ)) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
            Real.exp (-(L.slot j').x / 2)) ≤
        ∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2) := by
    intro j
    have hfactor_nonneg : (0 : ℝ) ≤
        (1 + Real.exp (-L.ret.gap)) / 2 := by
      have h := Real.exp_pos (-L.ret.gap)
      linarith only [h]
    have hFP_le : (∑ i, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2)) ≤
        (L.ret.p.val : ℝ) * Real.exp ((L.slot (j, false)).x) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp_le : Real.exp ((L.slot (i, false)).x / 2) ≤
          (L.ret.p.val : ℝ) * Real.exp ((L.slot (j, false)).x) *
            Real.exp (-(L.slot (i, false)).x / 2) := by
        have h1 : Real.exp ((L.slot (i, false)).x) ≤
            (L.ret.p.val : ℝ) *
              Real.exp ((L.slot (j, false)).x) := by
          have h := hspan i j
          have heq : Real.exp ((L.slot (i, false)).x -
                (L.slot (j, false)).x) *
              Real.exp ((L.slot (j, false)).x) =
              Real.exp ((L.slot (i, false)).x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hmul := mul_le_mul_of_nonneg_right h
            (Real.exp_pos ((L.slot (j, false)).x)).le
          linarith only [hmul, heq]
        have heq : Real.exp ((L.slot (i, false)).x / 2) =
            Real.exp ((L.slot (i, false)).x) *
              Real.exp (-(L.slot (i, false)).x / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [heq]
        have hmul := mul_le_mul_of_nonneg_right h1
          (Real.exp_pos (-(L.slot (i, false)).x / 2)).le
        have heq2 : (L.ret.p.val : ℝ) *
              Real.exp ((L.slot (j, false)).x) *
              Real.exp (-(L.slot (i, false)).x / 2) =
            ((L.ret.p.val : ℝ) *
              Real.exp ((L.slot (j, false)).x)) *
              Real.exp (-(L.slot (i, false)).x / 2) := by ring
        linarith only [hmul, heq2]
      have h := mul_le_mul_of_nonneg_left hexp_le (hw_nonneg i)
      have heq : (L.ret.p.val : ℝ) *
            Real.exp ((L.slot (j, false)).x) *
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m *
              Real.exp (-(L.slot (i, false)).x / 2)) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            ((L.ret.p.val : ℝ) *
              Real.exp ((L.slot (j, false)).x) *
              Real.exp (-(L.slot (i, false)).x / 2)) := by ring
      have heq2 : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp ((L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp ((L.slot (i, false)).x / 2) := by ring
      linarith only [h, heq, heq2]
    have hFM_le : (Real.exp ((L.slot (j, false)).x) /
          (L.ret.p.val : ℝ)) *
          (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2)) ≤
        ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp_le : (Real.exp ((L.slot (j, false)).x) /
            (L.ret.p.val : ℝ)) *
            Real.exp (-(L.slot (i, false)).x / 2) ≤
          Real.exp ((L.slot (i, false)).x / 2) := by
        have h1 : Real.exp ((L.slot (j, false)).x) ≤
            (L.ret.p.val : ℝ) *
              Real.exp ((L.slot (i, false)).x) := by
          have h := hspan j i
          have heq : Real.exp ((L.slot (j, false)).x -
                (L.slot (i, false)).x) *
              Real.exp ((L.slot (i, false)).x) =
              Real.exp ((L.slot (j, false)).x) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have hmul := mul_le_mul_of_nonneg_right h
            (Real.exp_pos ((L.slot (i, false)).x)).le
          linarith only [hmul, heq]
        rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
        have heq : Real.exp ((L.slot (i, false)).x / 2) *
              (L.ret.p.val : ℝ) =
            ((L.ret.p.val : ℝ) *
              Real.exp ((L.slot (i, false)).x)) *
              Real.exp (-(L.slot (i, false)).x / 2) := by
          have hexp : Real.exp ((L.slot (i, false)).x / 2) =
              Real.exp ((L.slot (i, false)).x) *
                Real.exp (-(L.slot (i, false)).x / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          ring
        have hmul := mul_le_mul_of_nonneg_right h1
          (Real.exp_pos (-(L.slot (i, false)).x / 2)).le
        linarith only [hmul, heq]
      have h := mul_le_mul_of_nonneg_left hexp_le (hw_nonneg i)
      have heq : (Real.exp ((L.slot (j, false)).x) /
            (L.ret.p.val : ℝ)) *
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m *
              Real.exp (-(L.slot (i, false)).x / 2)) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            ((Real.exp ((L.slot (j, false)).x) /
              (L.ret.p.val : ℝ)) *
              Real.exp (-(L.slot (i, false)).x / 2)) := by ring
      have heq2 : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp ((L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp ((L.slot (i, false)).x / 2) := by ring
      linarith only [h, heq, heq2]
    constructor
    · rw [hPP, hPM]
      have h := mul_le_mul_of_nonneg_left hFP_le
        (by linarith only [hfactor_nonneg] :
          (0 : ℝ) ≤ 1 + Real.exp (-L.ret.gap))
      have heq : (1 + Real.exp (-L.ret.gap)) *
            ((L.ret.p.val : ℝ) * Real.exp ((L.slot (j, false)).x) *
              ∑ i, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m *
                Real.exp (-(L.slot (i, false)).x / 2)) =
          ((1 + Real.exp (-L.ret.gap)) / 2) *
            (L.ret.p.val : ℝ) * Real.exp ((L.slot (j, false)).x) *
            (2 * ∑ i, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m *
              Real.exp (-(L.slot (i, false)).x / 2)) := by ring
      linarith only [h, heq]
    · rw [hPP, hPM]
      have h := mul_le_mul_of_nonneg_left hFM_le hfactor_nonneg
      have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
            (Real.exp ((L.slot (j, false)).x) /
              (L.ret.p.val : ℝ)) *
            (2 * ∑ i, (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m *
              Real.exp (-(L.slot (i, false)).x / 2)) =
          ((1 + Real.exp (-L.ret.gap)) / 2) *
            ((Real.exp ((L.slot (j, false)).x) /
              (L.ret.p.val : ℝ)) *
              (2 * ∑ i, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m *
                Real.exp (-(L.slot (i, false)).x / 2))) := by ring
      have heq2 : ((1 + Real.exp (-L.ret.gap)) / 2) *
            ((Real.exp ((L.slot (j, false)).x) /
              (L.ret.p.val : ℝ)) *
              (2 * ∑ i, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m *
                Real.exp (-(L.slot (i, false)).x / 2))) =
          (1 + Real.exp (-L.ret.gap)) *
            ((Real.exp ((L.slot (j, false)).x) /
              (L.ret.p.val : ℝ)) *
              ∑ i, (L.slot (i, false)).ℓ *
                (L.slot (i, false)).b * (L.slot (i, false)).m *
                Real.exp (-(L.slot (i, false)).x / 2)) := by ring
      linarith only [h, heq, heq2]
  have hcond_neg : (∀ i : I, (L.slot (i, false)).x ≤ 0) →
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((L.slot j).x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp (-(L.slot j).x / 2)) := by
    intro hx
    have hFP_le : (∑ i, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2)) ≤
        ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp (-(L.slot (i, false)).x / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp_le : Real.exp ((L.slot (i, false)).x / 2) ≤
          Real.exp (-(L.slot (i, false)).x / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hx i])
      have h := mul_le_mul_of_nonneg_left hexp_le (hw_nonneg i)
      have heq : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp ((L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp ((L.slot (i, false)).x / 2) := by ring
      have heq2 : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp (-(L.slot (i, false)).x / 2) := by ring
      linarith only [h, heq, heq2]
    rw [hPP, hPM]
    have hfactor_nonneg : (0 : ℝ) ≤
        (1 + Real.exp (-L.ret.gap)) / 2 := by
      have h := Real.exp_pos (-L.ret.gap)
      linarith only [h]
    have h := mul_le_mul_of_nonneg_left hFP_le
      (by linarith only [hfactor_nonneg] :
        (0 : ℝ) ≤ 1 + Real.exp (-L.ret.gap))
    have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
          (2 * ∑ i, (L.slot (i, false)).ℓ *
            (L.slot (i, false)).b * (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2)) =
        (1 + Real.exp (-L.ret.gap)) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2) := by ring
    linarith only [h, heq]
  have hcond_pos : (∀ i : I, 0 ≤ (L.slot (i, false)).x) →
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp (-(L.slot j).x / 2)) ≤
        2 * ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2) := by
    intro hx
    have hFM_le : (∑ i, (L.slot (i, false)).ℓ *
          (L.slot (i, false)).b * (L.slot (i, false)).m *
          Real.exp (-(L.slot (i, false)).x / 2)) ≤
        ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp ((L.slot (i, false)).x / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hexp_le : Real.exp (-(L.slot (i, false)).x / 2) ≤
          Real.exp ((L.slot (i, false)).x / 2) :=
        Real.exp_le_exp.mpr (by linarith only [hx i])
      have h := mul_le_mul_of_nonneg_left hexp_le (hw_nonneg i)
      have heq : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-(L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp (-(L.slot (i, false)).x / 2) := by ring
      have heq2 : (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp ((L.slot (i, false)).x / 2) =
          ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) *
            Real.exp ((L.slot (i, false)).x / 2) := by ring
      linarith only [h, heq, heq2]
    rw [hPM]
    linarith only [hFM_le]
  exact ⟨hcover_eq, hmom_half, hPP, hPM, hmom_neg_le, hPM_le,
    hmom_half_nonneg, hmom_neg_nonneg, hcoef_factor,
    hcoef_cover, hratio, hcond_neg, hcond_pos⟩

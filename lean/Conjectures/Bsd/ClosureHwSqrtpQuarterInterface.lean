import Mathlib
import Conjectures.Bsd.ClosureHwMomentQuarterSpan
import Conjectures.Bsd.ClosureHwMomentPositionCover

/- The sqrt p reward coefficient against the quarter
moments.  The quarter-moment product bound gives the
ell b m sum squared at most 18 cover, the sum itself
at most 3 sqrt (2 cover), moment 0 at most
sqrt (2 cover), and the two position sums with weights
exp (x / 4) and exp (-x / 4) multiply to at most
18 cover.  The coefficient sqrt p is exp (logp / 2),
the square of exp (logp / 4), the same fourth root
that bounds false-slot position ratios, so the
coefficient times the quarter-moment product is at
most the coefficient times 2 cover.  The sqrt p
coefficient remains and uniform Budgets is not
proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwSqrtpQuarterInterfaceAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwSqrtpQuarterInterfaceAux

open ClosureHwSqrtpQuarterInterfaceAux in
theorem Conjectures.Bsd.ClosureHwSqrtpQuarterInterface :
    ((∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.moment (1 / 4) * L.moment (-1 / 4) ≤ 2 * L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ^ 2 ≤ 18 * L.cover ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤ 3 * Real.sqrt (2 * L.cover) ∧ L.moment 0 ≤ Real.sqrt (2 * L.cover) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((1 / 4) * (L.slot j).x)) ≤ 3 * L.moment (1 / 4) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((-1 / 4) * (L.slot j).x)) ≤ 3 * L.moment (-1 / 4) ∧ (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((1 / 4) * (L.slot j).x)) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((-1 / 4) * (L.slot j).x)) ≤ 18 * L.cover) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ C : ℝ, 0 < C → Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) = Real.sqrt (L.ret.p.val : ℝ) ∧ Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 4) = Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) ∧ Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 4) ^ 2 = Real.sqrt (L.ret.p.val : ℝ) ∧ Real.sqrt (L.ret.p.val : ℝ) = Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) = 2 * C + 4 * C * Real.exp (Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) / Real.log 2 ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) ≤ (2 * C + 4 * C / Real.log 2) * Real.sqrt (L.ret.p.val : ℝ) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (L.moment (1 / 4) * L.moment (-1 / 4)) ≤ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * L.cover) ∧ ∀ i j : I, Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 4) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)))) := by
  constructor
  · intro I E _ _ L
    have hq := Conjectures.Bsd.ClosureHwMomentQuarterSpan.1 L
    have hprod : L.moment (1 / 4) * L.moment (-1 / 4) ≤
        2 * L.cover := hq.2.2.1
    have hsq : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ^ 2 ≤ 18 * L.cover := by
      nlinarith only [hq.2.2.2.1, hprod]
    have hsum_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le
    have hsum_le : (∑ j, (L.slot j).ℓ * (L.slot j).b *
          (L.slot j).m) ≤ 3 * Real.sqrt (2 * L.cover) := by
      have h1 : (∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m) ≤ Real.sqrt (18 * L.cover) :=
        Real.le_sqrt_of_sq_le hsq
      have h2 : Real.sqrt (18 * L.cover) =
          3 * Real.sqrt (2 * L.cover) := by
        have h9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        have heq : (18 : ℝ) * L.cover = 9 * (2 * L.cover) := by
          ring
        rw [heq, Real.sqrt_mul (by norm_num), h9]
      linarith only [h1, h2]
    have hm0 : L.moment 0 ≤ Real.sqrt (2 * L.cover) :=
      Real.le_sqrt_of_sq_le hq.2.2.2.2
    have hpos14 := Conjectures.Bsd.ClosureHwMomentPositionCover.2
      L (1 / 4) (by norm_num) (by norm_num)
    have hposm14 := Conjectures.Bsd.ClosureHwMomentPositionCover.2
      L (-1 / 4) (by norm_num) (by norm_num)
    have hPp : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((1 / 4) * (L.slot j).x)) ≤
        3 * L.moment (1 / 4) := hpos14.2.1
    have hPm : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((-1 / 4) * (L.slot j).x)) ≤
        3 * L.moment (-1 / 4) := hposm14.2.1
    have hPp_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((1 / 4) * (L.slot j).x) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le)
          (Real.exp_pos _).le
    have hPm_nonneg : (0 : ℝ) ≤
        ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
          Real.exp ((-1 / 4) * (L.slot j).x) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le)
          (Real.exp_pos _).le
    have hPprod : (∑ j, (L.slot j).ℓ * (L.slot j).b *
            (L.slot j).m * Real.exp ((1 / 4) * (L.slot j).x)) *
          (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
            Real.exp ((-1 / 4) * (L.slot j).x)) ≤
        18 * L.cover := by
      have hmul := mul_le_mul hPp hPm hPm_nonneg
        (by linarith only [hPp, hPp_nonneg] :
          (0 : ℝ) ≤ 3 * L.moment (1 / 4))
      nlinarith only [hmul, hprod]
    exact ⟨hprod, hsq, hsum_le, hm0, hPp, hPm, hPprod⟩
  · intro I E _ _ S L hL C hC
    have hp2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
      have h := L.ret.p.2.two_le
      exact_mod_cast h
    have hp_pos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
      linarith only [hp2]
    have hexp_logp : Real.exp (logp L.ret.p) =
        (L.ret.p.val : ℝ) := by
      unfold logp
      rw [Real.exp_log hp_pos]
    have hexp_half : Real.exp (logp L.ret.p / 2) =
        Real.sqrt (L.ret.p.val : ℝ) := by
      have hsq : Real.exp (logp L.ret.p / 2) ^ 2 =
          (L.ret.p.val : ℝ) := by
        rw [← Real.exp_nat_mul]
        have heq : (2 : ℕ) * (logp L.ret.p / 2) = logp L.ret.p := by
          simp
          ring
        rw [heq, hexp_logp]
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hexp_quarter : Real.exp (logp L.ret.p / 4) =
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
      have hsq : Real.exp (logp L.ret.p / 4) ^ 2 =
          Real.sqrt (L.ret.p.val : ℝ) := by
        rw [← Real.exp_nat_mul]
        have heq : (2 : ℕ) * (logp L.ret.p / 4) =
            logp L.ret.p / 2 := by
          simp
          ring
        rw [heq, hexp_half]
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hquarter_sq : Real.exp (logp L.ret.p / 4) ^ 2 =
        Real.sqrt (L.ret.p.val : ℝ) := by
      rw [hexp_quarter, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hsqrt_factor : Real.sqrt (L.ret.p.val : ℝ) =
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) :=
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (L.ret.p.val : ℝ) := by
      rw [Real.one_le_sqrt]
      linarith only [hp2]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hcoef_eq : (2 * C + 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) =
        2 * C + 4 * C * Real.exp (logp L.ret.p / 2) / Real.log 2 := by
      rw [hexp_half]
    have hcoef_le : (2 * C + 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) ≤
        (2 * C + 4 * C / Real.log 2) *
          Real.sqrt (L.ret.p.val : ℝ) := by
      have h1 : 2 * C ≤ 2 * C * Real.sqrt (L.ret.p.val : ℝ) := by
        nlinarith only [hC, hsqrt_ge1,
          mul_le_mul_of_nonneg_left hsqrt_ge1
            (by linarith only [hC] : (0 : ℝ) ≤ 2 * C)]
      have heq : (2 * C + 4 * C / Real.log 2) *
            Real.sqrt (L.ret.p.val : ℝ) =
          2 * C * Real.sqrt (L.ret.p.val : ℝ) +
            4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
        field_simp
      linarith only [h1, heq]
    have hcoef_nonneg : (0 : ℝ) ≤ 2 * C + 4 * C *
        Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
      have h1 : (0 : ℝ) ≤ 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          (Real.sqrt_nonneg _)) hlog2.le
      linarith only [hC, h1]
    have hprod := (Conjectures.Bsd.ClosureHwMomentQuarterSpan.1
      L).2.2.1
    have hcoef_prod : (2 * C + 4 * C *
          Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) *
          (L.moment (1 / 4) * L.moment (-1 / 4)) ≤
        (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) /
          Real.log 2) * (2 * L.cover) :=
      mul_le_mul_of_nonneg_left hprod hcoef_nonneg
    refine ⟨hexp_half, hexp_quarter, hquarter_sq, hsqrt_factor,
      hcoef_eq, hcoef_le, hcoef_prod, fun i j => ?_⟩
    exact (Conjectures.Bsd.ClosureHwMomentQuarterSpan.2
      L hL i j).2.1

import Mathlib
import Conjectures.Bsd.ClosureHwSqrtpMomentHalfCancel

/- Mining the source of x normalization.  The
Legal span condition only bounds relative false
positions: differences are below logp, and a
center c exists with every false x within
logp / 2 of c, so centered position sums differ
from the unweighted sum by at most a fourth-root
p factor.  The absolute origin is not in Legal:
one reference slot at x <= 0 still leaves a p
factor in the position-sum ratio, x <= -logp / 2
leaves sqrt p, and only x <= -logp or all x <= 0
removes sqrt p.  The normalization input is
still missing and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwXNormalizeSourceAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwXNormalizeSourceAux

open ClosureHwXNormalizeSourceAux in
theorem Conjectures.Bsd.ClosureHwXNormalizeSource :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ C : ℝ, 0 < C → (∀ i j : I, (L.slot (i, false)).x - (L.slot (j, false)).x < Conjectures.Bsd.SeedTests.Window.logp L.ret.p ∧ (L.slot (j, false)).x - (L.slot (i, false)).x < Conjectures.Bsd.SeedTests.Window.logp L.ret.p) ∧ (∀ i j : I, Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 2) ≤ Real.sqrt (L.ret.p.val : ℝ) ∧ Real.exp (((L.slot (i, false)).x - (L.slot (j, false)).x) / 4) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ))) ∧ (∃ c : ℝ, (∀ i : I, |(L.slot (i, false)).x - c| ≤ Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2) ∧ (∀ i : I, Real.exp (((L.slot (i, false)).x - c) / 2) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) ∧ Real.exp (-((L.slot (i, false)).x - c) / 2) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ))) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (((L.slot (i, false)).x - c) / 2)) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (((L.slot (i, false)).x - c) / 2)) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (-((L.slot (i, false)).x - c) / 2)) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ∧ (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m) ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) * (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b * (L.slot (i, false)).m * Real.exp (-((L.slot (i, false)).x - c) / 2))) ∧ (∀ j : I, (L.slot (j, false)).x ≤ 0 → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (L.ret.p.val : ℝ) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2))) ∧ (∀ j : I, (L.slot (j, false)).x ≤ -Conjectures.Bsd.SeedTests.Window.logp L.ret.p / 2 → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * Real.sqrt (L.ret.p.val : ℝ) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2))) ∧ (∀ j : I, (L.slot (j, false)).x ≤ -Conjectures.Bsd.SeedTests.Window.logp L.ret.p → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2))) ∧ ((∀ i : I, (L.slot (i, false)).x ≤ 0) → (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp ((L.slot j).x / 2)) ≤ ((1 + Real.exp (-L.ret.gap)) / 2) * (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m * Real.exp (-(L.slot j).x / 2))) ∧ (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * L.cover ≤ 538 / 69 * C * (Real.sqrt (L.ret.p.val : ℝ) * L.moment (-1 / 2)) * L.moment (1 / 2)) := by
  intro I E _ _ S L hL C hC
  have hp2 : (2 : ℝ) ≤ (L.ret.p.val : ℝ) := by
    have h := L.ret.p.2.two_le
    exact_mod_cast h
  have hp_pos : (0 : ℝ) < (L.ret.p.val : ℝ) := by
    linarith only [hp2]
  have hlogp_pos : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (L.ret.p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  have hqq_pos : (0 : ℝ) <
      Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) :=
    Real.sqrt_pos.mpr hsqrt_pos
  have hexp_half : Real.exp (logp L.ret.p / 2) =
      Real.sqrt (L.ret.p.val : ℝ) := by
    have hsq : (Real.exp (logp L.ret.p / 2)) ^ 2 =
        (L.ret.p.val : ℝ) := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      have heq : 2 * (logp L.ret.p / 2) = logp L.ret.p := by
        ring
      rw [heq]
      unfold logp
      exact Real.exp_log hp_pos
    rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
  have hexp_quarter : Real.exp (logp L.ret.p / 4) =
      Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
    have hsq1 : (Real.exp (logp L.ret.p / 4)) ^ 2 =
        Real.sqrt (L.ret.p.val : ℝ) := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      have heq : 2 * (logp L.ret.p / 4) = logp L.ret.p / 2 := by
        ring
      rw [heq, hexp_half]
    have hsq2 : (Real.sqrt (Real.sqrt (L.ret.p.val : ℝ))) ^ 2 =
        Real.sqrt (L.ret.p.val : ℝ) :=
      Real.sq_sqrt hsqrt_pos.le
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [hsq1, hsq2] :
        (Real.exp (logp L.ret.p / 4)) ^ 2 =
          (Real.sqrt (Real.sqrt (L.ret.p.val : ℝ))) ^ 2)
    cases h with
    | inl h => exact h
    | inr h =>
      have h1 := Real.exp_pos (logp L.ret.p / 4)
      linarith only [h, h1, hqq_pos]
  have hdiff : ∀ i j : I,
      (L.slot (i, false)).x - (L.slot (j, false)).x <
        logp L.ret.p ∧
      (L.slot (j, false)).x - (L.slot (i, false)).x <
        logp L.ret.p := by
    intro i j
    constructor
    · have h := hL.span i j
      linarith only [h, (L.slot (i, false)).pos]
    · have h := hL.span j i
      linarith only [h, (L.slot (j, false)).pos]
  have hexp_diff : ∀ i j : I,
      Real.exp (((L.slot (i, false)).x -
        (L.slot (j, false)).x) / 2) ≤
        Real.sqrt (L.ret.p.val : ℝ) ∧
      Real.exp (((L.slot (i, false)).x -
        (L.slot (j, false)).x) / 4) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
    intro i j
    constructor
    · rw [← hexp_half]
      exact Real.exp_le_exp.mpr
        (by linarith only [(hdiff i j).1])
    · rw [← hexp_quarter]
      exact Real.exp_le_exp.mpr
        (by linarith only [(hdiff i j).1])
  have hw_nonneg : ∀ i : I, (0 : ℝ) ≤
      (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
        (L.slot (i, false)).m :=
    fun i => mul_nonneg (mul_nonneg (L.slot (i, false)).pos.le
      (strip_b_pos _).le) (L.slot (i, false)).weight.le
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i : I,
      |(L.slot (i, false)).x - c| ≤ logp L.ret.p / 2 := by
    by_cases hI : Nonempty I
    · obtain ⟨i0⟩ := hI
      set a : ℝ := Finset.univ.inf' ⟨i0, Finset.mem_univ i0⟩
        (fun i => (L.slot (i, false)).x) with hadef
      set b : ℝ := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩
        (fun i => (L.slot (i, false)).x) with hbdef
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf'
        ⟨i0, Finset.mem_univ i0⟩
        (fun i => (L.slot (i, false)).x)
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup'
        ⟨i0, Finset.mem_univ i0⟩
        (fun i => (L.slot (i, false)).x)
      have hba : b - a ≤ logp L.ret.p := by
        have hj' : a = (L.slot (j, false)).x := hj
        have hk' : b = (L.slot (k, false)).x := hk
        rw [hj', hk']
        have h := (hdiff k j).1
        linarith only [h]
      refine ⟨(a + b) / 2, fun i => ?_⟩
      have hai : a ≤ (L.slot (i, false)).x :=
        Finset.inf'_le (fun i => (L.slot (i, false)).x)
          (Finset.mem_univ i)
      have hbi : (L.slot (i, false)).x ≤ b :=
        Finset.le_sup' (fun i => (L.slot (i, false)).x)
          (Finset.mem_univ i)
      rw [abs_le]
      constructor <;> linarith only [hai, hbi, hba]
    · refine ⟨0, fun i => ?_⟩
      exact absurd ⟨i⟩ hI
  have hexp_center : ∀ i : I,
      Real.exp (((L.slot (i, false)).x - c) / 2) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) ∧
      Real.exp (-((L.slot (i, false)).x - c) / 2) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
    intro i
    have h := abs_le.mp (hc i)
    constructor
    · have heq : logp L.ret.p / 4 =
          (logp L.ret.p / 2) / 2 := by ring
      rw [← hexp_quarter, heq]
      exact Real.exp_le_exp.mpr (by linarith only [h.2])
    · have heq : logp L.ret.p / 4 =
          (logp L.ret.p / 2) / 2 := by ring
      rw [← hexp_quarter, heq]
      exact Real.exp_le_exp.mpr (by linarith only [h.1])
  have hneg_center : ∀ i : I,
      Real.exp (-(((L.slot (i, false)).x - c) / 2)) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by
    intro i
    have heq : -(((L.slot (i, false)).x - c) / 2) =
        -((L.slot (i, false)).x - c) / 2 := by ring
    rw [heq]
    exact (hexp_center i).2
  have hcenter_sums :
      (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp (((L.slot (i, false)).x - c) / 2)) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m ∧
      (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (((L.slot (i, false)).x - c) / 2) ∧
      (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
          (L.slot (i, false)).m *
          Real.exp (-((L.slot (i, false)).x - c) / 2)) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m ∧
      (∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m) ≤
        Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
          ∑ i, (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m *
            Real.exp (-((L.slot (i, false)).x - c) / 2) := by
    have hterm : ∀ i : I, ∀ s : ℝ,
        Real.exp s ≤ Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) →
        Real.exp (-s) ≤
          Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) →
        (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m * Real.exp s ≤
          Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m) ∧
        (L.slot (i, false)).ℓ * (L.slot (i, false)).b *
            (L.slot (i, false)).m ≤
          Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m * Real.exp s) := by
      intro i s hs hns
      constructor
      · have h := mul_le_mul_of_nonneg_left hs (hw_nonneg i)
        have heq : (L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m *
              Real.exp s =
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m) * Real.exp s := by ring
        have heq2 : Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
              ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
                (L.slot (i, false)).m) =
            ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
              (L.slot (i, false)).m) *
              Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by ring
        linarith only [h, heq, heq2]
      · have hprod : Real.exp s * Real.exp (-s) = 1 := by
          rw [← Real.exp_add]
          simp
        have h1 : (1 : ℝ) ≤
            Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
              Real.exp s := by
          have h := mul_le_mul_of_nonneg_right hns
            (Real.exp_pos s).le
          have heq : Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
                Real.exp s =
              Real.exp s *
                Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) := by ring
          nlinarith only [h, hprod, heq, Real.exp_pos s]
        have h := mul_le_mul_of_nonneg_left h1 (hw_nonneg i)
        have heq : ((L.slot (i, false)).ℓ *
              (L.slot (i, false)).b * (L.slot (i, false)).m) *
              (Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
                Real.exp s) =
            Real.sqrt (Real.sqrt (L.ret.p.val : ℝ)) *
              ((L.slot (i, false)).ℓ * (L.slot (i, false)).b *
                (L.slot (i, false)).m * Real.exp s) := by ring
        nlinarith only [h, heq, hw_nonneg i]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [Finset.mul_sum] <;>
      refine Finset.sum_le_sum fun i _ => ?_
    · exact (hterm i _ (hexp_center i).1 (hneg_center i)).1
    · exact (hterm i _ (hexp_center i).1 (hneg_center i)).2
    · have h := hterm i (-((L.slot (i, false)).x - c) / 2)
        (hexp_center i).2 (by
          have heq : -(-((L.slot (i, false)).x - c) / 2) =
              ((L.slot (i, false)).x - c) / 2 := by ring
          rw [heq]
          exact (hexp_center i).1)
      exact h.1
    · have h := hterm i (-((L.slot (i, false)).x - c) / 2)
        (hexp_center i).2 (by
          have heq : -(-((L.slot (i, false)).x - c) / 2) =
              ((L.slot (i, false)).x - c) / 2 := by ring
          rw [heq]
          exact (hexp_center i).1)
      exact h.2
  have h33 := Conjectures.Bsd.ClosureHwSqrtpMomentHalfCancel
    L hL C hC
  have hratio := h33.2.2.2.2.2.2.2.2.2.2.1
  have hcond_neg := h33.2.2.2.2.2.2.2.2.2.2.2.1
  have hcoef_cover := h33.2.2.2.2.2.2.2.2.2.1
  have hK_nonneg : (0 : ℝ) ≤
      (1 + Real.exp (-L.ret.gap)) / 2 := by
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hPM_nonneg : (0 : ℝ) ≤
      ∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m *
        Real.exp (-(L.slot j).x / 2) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (L.slot j).pos.le
        (strip_b_pos _).le) (L.slot j).weight.le)
        (Real.exp_pos _).le
  have hthresh : ∀ j : I, ∀ r : ℝ,
      Real.exp ((L.slot (j, false)).x) ≤ r →
      (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          ((L.ret.p.val : ℝ) * r) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
    intro j r hr
    have h := (hratio j).1
    have hmul : ((1 + Real.exp (-L.ret.gap)) / 2) *
          (L.ret.p.val : ℝ) *
          Real.exp ((L.slot (j, false)).x) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          ((L.ret.p.val : ℝ) * r) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
      have hcoef : ((1 + Real.exp (-L.ret.gap)) / 2) *
            (L.ret.p.val : ℝ) *
            Real.exp ((L.slot (j, false)).x) ≤
          ((1 + Real.exp (-L.ret.gap)) / 2) *
            ((L.ret.p.val : ℝ) * r) := by
        have h1 := mul_le_mul_of_nonneg_left hr
          (mul_nonneg hK_nonneg hp_pos.le)
        have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
              (L.ret.p.val : ℝ) *
              Real.exp ((L.slot (j, false)).x) =
            (((1 + Real.exp (-L.ret.gap)) / 2) *
              (L.ret.p.val : ℝ)) *
              Real.exp ((L.slot (j, false)).x) := by ring
        have heq2 : ((1 + Real.exp (-L.ret.gap)) / 2) *
              ((L.ret.p.val : ℝ) * r) =
            (((1 + Real.exp (-L.ret.gap)) / 2) *
              (L.ret.p.val : ℝ)) * r := by ring
        linarith only [h1, heq, heq2]
      have h2 := mul_le_mul_of_nonneg_right hcoef hPM_nonneg
      have heq : (((1 + Real.exp (-L.ret.gap)) / 2) *
            (L.ret.p.val : ℝ) *
            Real.exp ((L.slot (j, false)).x)) *
            (∑ j', (L.slot j').ℓ * (L.slot j').b *
              (L.slot j').m * Real.exp (-(L.slot j').x / 2)) =
          ((1 + Real.exp (-L.ret.gap)) / 2) *
            (L.ret.p.val : ℝ) *
            Real.exp ((L.slot (j, false)).x) *
            (∑ j', (L.slot j').ℓ * (L.slot j').b *
              (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
        ring
      have heq2 : (((1 + Real.exp (-L.ret.gap)) / 2) *
            ((L.ret.p.val : ℝ) * r)) *
            (∑ j', (L.slot j').ℓ * (L.slot j').b *
              (L.slot j').m * Real.exp (-(L.slot j').x / 2)) =
          ((1 + Real.exp (-L.ret.gap)) / 2) *
            ((L.ret.p.val : ℝ) * r) *
            (∑ j', (L.slot j').ℓ * (L.slot j').b *
              (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
        ring
      linarith only [h2, heq, heq2]
    linarith only [h, hmul]
  have hthresh0 : ∀ j : I, (L.slot (j, false)).x ≤ 0 →
      (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (L.ret.p.val : ℝ) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
    intro j hj
    have h := hthresh j 1 (by
      have h1 : Real.exp ((L.slot (j, false)).x) ≤
          Real.exp 0 := Real.exp_le_exp.mpr hj
      simpa using h1)
    have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
          ((L.ret.p.val : ℝ) * 1) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) =
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (L.ret.p.val : ℝ) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
      ring
    linarith only [h, heq]
  have hthresh_half : ∀ j : I,
      (L.slot (j, false)).x ≤ -logp L.ret.p / 2 →
      (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          Real.sqrt (L.ret.p.val : ℝ) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
    intro j hj
    have hexp_le : Real.exp ((L.slot (j, false)).x) ≤
        1 / Real.sqrt (L.ret.p.val : ℝ) := by
      have h1 : Real.exp ((L.slot (j, false)).x) ≤
          Real.exp (-logp L.ret.p / 2) :=
        Real.exp_le_exp.mpr hj
      have h2 : Real.exp (-logp L.ret.p / 2) =
          1 / Real.sqrt (L.ret.p.val : ℝ) := by
        rw [show -logp L.ret.p / 2 = -(logp L.ret.p / 2) by ring,
          Real.exp_neg, hexp_half, one_div]
      linarith only [h1, h2]
    have h := hthresh j (1 / Real.sqrt (L.ret.p.val : ℝ))
      hexp_le
    have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
          ((L.ret.p.val : ℝ) *
            (1 / Real.sqrt (L.ret.p.val : ℝ))) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) =
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          Real.sqrt (L.ret.p.val : ℝ) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
      have h1 : (L.ret.p.val : ℝ) *
            (1 / Real.sqrt (L.ret.p.val : ℝ)) =
          Real.sqrt (L.ret.p.val : ℝ) := by
        rw [mul_one_div, Real.div_sqrt]
      rw [h1]
    linarith only [h, heq]
  have hthresh_full : ∀ j : I,
      (L.slot (j, false)).x ≤ -logp L.ret.p →
      (∑ j', (L.slot j').ℓ * (L.slot j').b * (L.slot j').m *
          Real.exp ((L.slot j').x / 2)) ≤
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
    intro j hj
    have hexp_le : Real.exp ((L.slot (j, false)).x) ≤
        1 / (L.ret.p.val : ℝ) := by
      have h1 : Real.exp ((L.slot (j, false)).x) ≤
          Real.exp (-logp L.ret.p) :=
        Real.exp_le_exp.mpr hj
      have h2 : Real.exp (-logp L.ret.p) =
          1 / (L.ret.p.val : ℝ) := by
        rw [Real.exp_neg]
        unfold logp
        rw [Real.exp_log hp_pos, one_div]
      linarith only [h1, h2]
    have h := hthresh j (1 / (L.ret.p.val : ℝ)) hexp_le
    have heq : ((1 + Real.exp (-L.ret.gap)) / 2) *
          ((L.ret.p.val : ℝ) * (1 / (L.ret.p.val : ℝ))) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) =
        ((1 + Real.exp (-L.ret.gap)) / 2) *
          (∑ j', (L.slot j').ℓ * (L.slot j').b *
            (L.slot j').m * Real.exp (-(L.slot j').x / 2)) := by
      have h1 : (L.ret.p.val : ℝ) * (1 / (L.ret.p.val : ℝ)) = 1 :=
        mul_one_div_cancel hp_pos.ne'
      rw [h1]
      ring
    linarith only [h, heq]
  exact ⟨hdiff, hexp_diff,
    ⟨c, hc, hexp_center, hcenter_sums.1, hcenter_sums.2.1,
      hcenter_sums.2.2.1, hcenter_sums.2.2.2⟩,
    hthresh0, hthresh_half, hthresh_full, hcond_neg,
    hcoef_cover⟩

import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwRetErrorSignCases

/- Diag against cost eliminates the `F` factor from the reward
bound: `diag <= cost` per slot gives `(sum sqrt diag)^2 <=
card * cost`, so the LB term is `coeff * card * cost` with no
`eta`/`N` growth.  The `card` factor is sharp for equal diag.
Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwDiagCardCostRewardAux

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  by_cases h : d.rank = true
  · unfold Recipe.fee
    rw [if_pos h]
    exact pow_pos d.jitter 2
  · unfold Recipe.fee
    rw [if_neg h]
    norm_num

lemma diag_le_cost (q : Strip) (d : Recipe) :
    q.diag d ≤ q.cost d ∧ 0 ≤ q.diag d := by
  obtain ⟨-, -, -, hdiag, hlin, -, hcost_eq⟩ :=
    Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d
  refine ⟨?_, hdiag⟩
  rw [hcost_eq]
  have h1 : q.diag d ≤ (d.N : ℝ) * q.diag d := by
    calc q.diag d = 1 * q.diag d := by ring
      _ ≤ (d.N : ℝ) * q.diag d :=
          mul_le_mul_of_nonneg_right d.casts hdiag
  have hfee := (fee_pos d).le
  linarith only [h1, hlin, hfee]

lemma layout_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ j, (L.slot j).diag L.d) ≤ L.cost ∧
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost ∧
    (∀ θ : Nat.Primes → ℝ,
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (L.cost + layoutError L θ)) ∧
    (∀ d0 : ℝ, (∀ j, (L.slot j).diag L.d = d0) →
      (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * d0 ∧
      (∑ j, (L.slot j).diag L.d) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * d0) ∧
    (∀ K : ℝ, 0 ≤ K →
      K * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        K * ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.cost) := by
  have hsum_diag : (∑ j, (L.slot j).diag L.d) ≤ L.cost := by
    have hcost_sum := (Conjectures.Bsd.ClosureHwBlemishExactCostCover.2
      L).2.2.2
    rw [hcost_sum]
    exact Finset.sum_le_sum fun j _ =>
      (diag_le_cost (L.slot j) L.d).1
  have hcauchy : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, (L.slot j).diag L.d) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : I × Bool => (1 : ℝ))
      (fun j => Real.sqrt ((L.slot j).diag L.d))
    have h1 : (∑ _j : I × Bool, (1 : ℝ) ^ 2) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
      rw [Finset.sum_const]
      simp
    have h2 : (∑ j, Real.sqrt ((L.slot j).diag L.d) ^ 2) =
        ∑ j, (L.slot j).diag L.d :=
      Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (diag_le_cost (L.slot j) L.d).2
    have h3 : (∑ j, (1 : ℝ) *
        Real.sqrt ((L.slot j).diag L.d)) =
        ∑ j, Real.sqrt ((L.slot j).diag L.d) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3] at h
    exact h
  have hcard_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) :=
    Nat.cast_nonneg _
  have hcard_cost : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost :=
    le_trans hcauchy
      (mul_le_mul_of_nonneg_left hsum_diag hcard_nonneg)
  refine ⟨hsum_diag, hcard_cost, ?_, ?_, ?_⟩
  · intro θ
    obtain ⟨-, -, -, -, -, -, -, -, herr_nonneg, -, -⟩ :=
      Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
    have hcost_le : L.cost ≤ L.cost + layoutError L θ := by
      linarith only [herr_nonneg]
    exact le_trans hcard_cost
      (mul_le_mul_of_nonneg_left hcost_le hcard_nonneg)
  · intro d0 hd0
    have hsum_sqrt : (∑ j, Real.sqrt ((L.slot j).diag L.d)) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          Real.sqrt d0 := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [hd0 j] :
        ∀ j ∈ Finset.univ,
          Real.sqrt ((L.slot j).diag L.d) = Real.sqrt d0),
        Finset.sum_const]
      simp [nsmul_eq_mul]
    have hsum_diag_eq : (∑ j, (L.slot j).diag L.d) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * d0 := by
      rw [Finset.sum_congr rfl (fun j _ => hd0 j),
        Finset.sum_const]
      simp [nsmul_eq_mul]
    refine ⟨?_, hsum_diag_eq⟩
    by_cases hcard0 :
        ((Finset.univ : Finset (I × Bool)).card : ℝ) = 0
    · rw [hsum_sqrt, hcard0]
      norm_num
    · have hnonempty : Nonempty (I × Bool) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        haveI := hempty
        simp at hcard0
      obtain ⟨j⟩ := hnonempty
      have hd0_nonneg : (0 : ℝ) ≤ d0 := by
        rw [← hd0 j]
        exact (diag_le_cost (L.slot j) L.d).2
      rw [hsum_sqrt, mul_pow, Real.sq_sqrt hd0_nonneg]
  · intro K hK
    have h := mul_le_mul_of_nonneg_left hcard_cost hK
    have heq : K * (((Finset.univ : Finset (I × Bool)).card : ℝ) *
        L.cost) =
        K * ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          L.cost := by ring
    linarith only [h, heq]

end ClosureHwDiagCardCostRewardAux

open ClosureHwDiagCardCostRewardAux in
theorem Conjectures.Bsd.ClosureHwDiagCardCostReward : (∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), q.diag d ≤ q.cost d ∧ 0 ≤ q.diag d) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, (L.slot j).diag L.d) ≤ L.cost ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost ∧ (∀ θ : Nat.Primes → ℝ, (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ d0 : ℝ, (∀ j, (L.slot j).diag L.d = d0) → (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 = ((Finset.univ : Finset (I × Bool)).card : ℝ) ^ 2 * d0 ∧ (∑ j, (L.slot j).diag L.d) = ((Finset.univ : Finset (I × Bool)).card : ℝ) * d0) ∧ (∀ K : ℝ, 0 ≤ K → K * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ K * ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) := by
  refine ⟨fun q d => diag_le_cost q d,
    fun L => layout_bounds L, ?_⟩
  intro S hKF
  obtain ⟨C, hC, hθ⟩ :=
    Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
  refine ⟨C, hC, fun θ => ?_⟩
  obtain ⟨R, hgauss, hlay⟩ := hθ θ
  refine ⟨R, hgauss, ?_⟩
  intro I E _ _ _ L hL χ
  have hreward := (hlay L hL χ).2.1
  obtain ⟨-, hcard_cost, hcard_err, -, -⟩ := layout_bounds L
  have hcoeff_nonneg : (0 : ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
        Real.log 2 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : (0 : ℝ) ≤ 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2 :=
      div_nonneg (by positivity) hlog2.le
    linarith only [hC, h1]
  have hlb1 : (2 * C + 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      (2 * C + 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost := by
    have h := mul_le_mul_of_nonneg_left hcard_cost hcoeff_nonneg
    have heq : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost) =
        (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.cost := by
      ring
    linarith only [h, heq]
  have hlb2 : (2 * C + 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      (2 * C + 2 * C *
        Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
          (L.cost + layoutError L θ) := by
    have h := mul_le_mul_of_nonneg_left (hcard_err θ) hcoeff_nonneg
    have heq : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (L.cost + layoutError L θ)) =
        (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (L.cost + layoutError L θ) := by ring
    linarith only [h, heq]
  constructor <;> linarith only [hreward, hlb1, hlb2]

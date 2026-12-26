import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

/- Pair-diag against cost: paired slots have diag ratio
`exp (-gap)`, and `N * diag <= slot cost`, so
`(sum sqrt diag)^2 <= pairFactor * (cost / N)` with
`pairFactor = |I| (1 + exp (-gap/2))^2 / (1 + exp (-gap))`
between `card / 2` and `card`.  This sharpens the
`coeff * card * cost` reward bound by the pair factor and `N`.
The `exp (span/2)` in `coeff` remains; uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwPairDiagCostRewardAux

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  by_cases h : d.rank = true
  · unfold Recipe.fee
    rw [if_pos h]
    exact pow_pos d.jitter 2
  · unfold Recipe.fee
    rw [if_neg h]
    norm_num

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.1

lemma lin_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.lin d :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.2.1

lemma cost_eq (q : Strip) (d : Recipe) :
    q.cost d = (d.N : ℝ) * q.diag d + q.lin d + d.fee :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.2.2.2

lemma gap_pos {I E : Type} (L : Layout I E) : 0 < L.ret.gap := by
  unfold Return.gap
  have hk : (0 : ℝ) < L.ret.k := by exact_mod_cast L.ret.hk
  have hlogp : (0 : ℝ) < logp L.ret.p := logp_pos L.ret.p
  positivity

lemma sum_diag_le_cost_div {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ j, (L.slot j).diag L.d) ≤ L.cost / (L.d.N : ℝ) := by
  have hN : (0 : ℝ) < L.d.N := by
    have h := L.d.casts
    linarith only [h]
  rw [le_div_iff₀ hN]
  have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
  rw [hcost_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [cost_eq]
  have hfee := (fee_pos L.d).le
  have hlin := lin_nonneg (L.slot j) L.d
  have heq : (L.slot j).diag L.d * (L.d.N : ℝ) =
      (L.d.N : ℝ) * (L.slot j).diag L.d := by ring
  linarith only [hfee, hlin, heq]

lemma diag_true {I E : Type} {S : Set Nat.Primes} (L : Layout I E)
    (hL : L.Legal S) (i : I) :
    (L.slot (i, true)).diag L.d =
      Real.exp (-L.ret.gap) * (L.slot (i, false)).diag L.d := by
  have hp := hL.pairs i
  unfold Strip.diag Strip.taxLog
  rw [hp.ℓ, hp.b, hp.m]
  have hexp : (Real.exp (-L.ret.gap / 2)) ^ 2 =
      Real.exp (-L.ret.gap) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have heq : ((L.slot (i, false)).b *
        ((L.slot (i, false)).m * Real.exp (-L.ret.gap / 2))) ^ 2 =
      ((L.slot (i, false)).b * (L.slot (i, false)).m) ^ 2 *
        Real.exp (-L.ret.gap) := by
    rw [mul_pow, mul_pow, hexp]
    ring
  rw [heq]
  ring

lemma sqrt_diag_true {I E : Type} {S : Set Nat.Primes}
    (L : Layout I E) (hL : L.Legal S) (i : I) :
    Real.sqrt ((L.slot (i, true)).diag L.d) =
      Real.exp (-L.ret.gap / 2) *
        Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [diag_true L hL i, Real.sqrt_mul (Real.exp_nonneg _)]
  congr 1
  have heq : Real.exp (-L.ret.gap) =
      (Real.exp (-L.ret.gap / 2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq, Real.sqrt_sq (Real.exp_pos _).le]

lemma sum_sqrt_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) =
      (1 + Real.exp (-L.ret.gap / 2)) *
        ∑ i, Real.sqrt ((L.slot (i, false)).diag L.d) := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, Real.sqrt ((L.slot (i, b)).diag L.d)) =
        (1 + Real.exp (-L.ret.gap / 2)) *
          Real.sqrt ((L.slot (i, false)).diag L.d) := by
    intro i
    rw [Fintype.sum_bool, sqrt_diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma sum_diag_eq {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, (L.slot j).diag L.d) =
      (1 + Real.exp (-L.ret.gap)) *
        ∑ i, (L.slot (i, false)).diag L.d := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : I,
      (∑ b : Bool, (L.slot (i, b)).diag L.d) =
        (1 + Real.exp (-L.ret.gap)) *
          (L.slot (i, false)).diag L.d := by
    intro i
    rw [Fintype.sum_bool, diag_true L hL i]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]

lemma cauchy_false {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ i, Real.sqrt ((L.slot (i, false)).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset I).card : ℝ) *
        ∑ i, (L.slot (i, false)).diag L.d := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I)
    (fun _ => (1 : ℝ))
    (fun i => Real.sqrt ((L.slot (i, false)).diag L.d))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  refine h.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (diag_nonneg _ _)]

lemma diagSq_le_pair_cost {I E : Type} [Fintype I] [Fintype E]
    {S : Set Nat.Primes} (L : Layout I E) (hL : L.Legal S) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
        (L.cost / (L.d.N : ℝ)) := by
  set t : ℝ := Real.exp (-L.ret.gap / 2) with htdef
  have ht2 : t ^ 2 = Real.exp (-L.ret.gap) := by
    rw [htdef, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hstep1 : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
        ∑ i, (L.slot (i, false)).diag L.d := by
    rw [sum_sqrt_eq L hL, mul_pow]
    have h := cauchy_false L
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (1 + t))
    calc (1 + t) ^ 2 *
          (∑ i, Real.sqrt ((L.slot (i, false)).diag L.d)) ^ 2
        ≤ (1 + t) ^ 2 * (((Finset.univ : Finset I).card : ℝ) *
            ∑ i, (L.slot (i, false)).diag L.d) := hmul
      _ = ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
            ∑ i, (L.slot (i, false)).diag L.d := by ring
  have hpair_eq : (((Finset.univ : Finset I).card : ℝ) *
        ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)))) *
        (∑ j, (L.slot j).diag L.d) =
      ((Finset.univ : Finset I).card : ℝ) * (1 + t) ^ 2 *
        ∑ i, (L.slot (i, false)).diag L.d := by
    rw [sum_diag_eq L hL]
    have hden : (1 : ℝ) + Real.exp (-L.ret.gap) ≠ 0 := by
      have h := Real.exp_pos (-L.ret.gap)
      positivity
    field_simp
  have hpair_nonneg : (0 : ℝ) ≤
      ((Finset.univ : Finset I).card : ℝ) *
        ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap))) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply div_nonneg (sq_nonneg _)
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hmul := mul_le_mul_of_nonneg_left
    (sum_diag_le_cost_div L) hpair_nonneg
  have heq : (((Finset.univ : Finset I).card : ℝ) *
        ((1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)))) *
        (L.cost / (L.d.N : ℝ)) =
      (((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap)))) *
        (L.cost / (L.d.N : ℝ)) := rfl
  linarith only [hstep1, hpair_eq, hmul, heq]

lemma pair_factor_bounds {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤
      ((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap))) ∧
    ((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap))) ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧
    ((Finset.univ : Finset I).card : ℝ) *
        ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
          (1 + Real.exp (-L.ret.gap))) ≤
      ((Finset.univ : Finset I).card : ℝ) *
        (1 + 2 * Real.exp (-L.ret.gap / 2)) := by
  set t : ℝ := Real.exp (-L.ret.gap / 2) with htdef
  have ht : (0 : ℝ) < t := Real.exp_pos _
  have ht_le : t ≤ 1 := by
    rw [htdef]
    have hgap := gap_pos L
    have h := Real.exp_le_exp.mpr
      (show -L.ret.gap / 2 ≤ 0 by linarith only [hgap])
    rwa [Real.exp_zero] at h
  have ht2 : t ^ 2 = Real.exp (-L.ret.gap) := by
    rw [htdef, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hden : (0 : ℝ) < 1 + Real.exp (-L.ret.gap) := by
    have h := Real.exp_pos (-L.ret.gap)
    linarith only [h]
  have hfrac_lo : (1 : ℝ) ≤
      (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) := by
    rw [le_div_iff₀ hden, ← ht2]
    nlinarith only [ht]
  have hfrac_hi : (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) ≤ 2 := by
    rw [div_le_iff₀ hden, ← ht2]
    nlinarith only [sq_nonneg (t - 1)]
  have hfrac_t : (1 + t) ^ 2 / (1 + Real.exp (-L.ret.gap)) ≤
      1 + 2 * t := by
    rw [div_le_iff₀ hden, ← ht2]
    nlinarith only [ht, sq_nonneg t,
      mul_nonneg ht.le (sq_nonneg t)]
  have hcardI : (0 : ℝ) ≤ ((Finset.univ : Finset I).card : ℝ) :=
    Nat.cast_nonneg _
  have hcard_eq : ((Finset.univ : Finset (I × Bool)).card : ℝ) =
      2 * ((Finset.univ : Finset I).card : ℝ) := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    push_cast
    ring
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_left hfrac_t hcardI⟩
  · rw [hcard_eq]
    have h := mul_le_mul_of_nonneg_left hfrac_lo hcardI
    linarith only [h]
  · rw [hcard_eq]
    have h := mul_le_mul_of_nonneg_left hfrac_hi hcardI
    linarith only [h]

end ClosureHwPairDiagCostRewardAux

open ClosureHwPairDiagCostRewardAux in
theorem Conjectures.Bsd.ClosureHwPairDiagCostReward : (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (∑ j, (L.slot j).diag L.d) ≤ (L.cost / (L.d.N : ℝ)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ)) ∧ ((Finset.univ : Finset (I × Bool)).card : ℝ) / 2 ≤ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) ∧ (((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) ≤ ((Finset.univ : Finset I).card : ℝ) * (1 + 2 * Real.exp (-L.ret.gap / 2))) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((((Finset.univ : Finset I).card : ℝ) * ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 / (1 + Real.exp (-L.ret.gap)))) * (L.cost / (L.d.N : ℝ))) ∧ L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost / (L.d.N : ℝ)))) := by
  refine ⟨?_, ?_⟩
  · intro I E _ _ S L hL
    obtain ⟨hlo, hhi, ht⟩ := pair_factor_bounds L
    exact ⟨sum_diag_le_cost_div L, diagSq_le_pair_cost L hL,
      hlo, hhi, ht⟩
  · intro S hKF
    obtain ⟨C, hC, hθ⟩ :=
      Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hlay⟩ := hθ θ
    refine ⟨R, hgauss, ?_⟩
    intro I E _ _ _ L hL χ
    have hreward := (hlay L hL χ).2.1
    have hdiagSq := diagSq_le_pair_cost L hL
    obtain ⟨-, hpair_le_card, -⟩ := pair_factor_bounds L
    have hcoeff_nonneg : (0 : ℝ) ≤
        2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 :=
        Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤ 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2 :=
        div_nonneg (by positivity) hlog2.le
      linarith only [hC, h1]
    have hcost_div_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) := by
      have hsum_nonneg : (0 : ℝ) ≤
          ∑ j, (L.slot j).diag L.d :=
        Finset.sum_nonneg fun j _ => diag_nonneg _ _
      linarith only [sum_diag_le_cost_div L, hsum_nonneg]
    have hlb1 : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          ((((Finset.univ : Finset I).card : ℝ) *
            ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
              (1 + Real.exp (-L.ret.gap)))) *
            (L.cost / (L.d.N : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiagSq hcoeff_nonneg
    have hlb2 : (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          ((((Finset.univ : Finset I).card : ℝ) *
            ((1 + Real.exp (-L.ret.gap / 2)) ^ 2 /
              (1 + Real.exp (-L.ret.gap)))) *
            (L.cost / (L.d.N : ℝ))) ≤
        (2 * C + 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2) *
          (((Finset.univ : Finset (I × Bool)).card : ℝ) *
            (L.cost / (L.d.N : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hcoeff_nonneg
      exact mul_le_mul_of_nonneg_right hpair_le_card
        hcost_div_nonneg
    constructor <;> linarith only [hreward, hlb1, hlb2]

import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDiagAbsorption
import Conjectures.Bsd.ClosureHwBlemishExactCostCover
import Conjectures.Bsd.ClosureHwRetErrorSignCases

/- Card against fee and cost: every slot costs at least the
recipe fee, so `card * fee <= cost`; for `rank = false` the fee
is `1` and `card <= cost`, while for `rank = true` the fee is
`eta^2` and `card * eta^2 <= cost`, so multi-slot card growth
is paid for by cost except through small `eta`.  Combined with
`(sum sqrt diag)^2 <= card * cost / N` this gives the quadratic
tradeoff `(sum sqrt diag)^2 <= cost^2 / (N * fee)` and the
corresponding reward bound.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwCardFeeCostTradeoffAux

lemma fee_pos (d : Recipe) : 0 < d.fee := by
  by_cases h : d.rank = true
  · unfold Recipe.fee
    rw [if_pos h]
    exact pow_pos d.jitter 2
  · unfold Recipe.fee
    rw [if_neg h]
    norm_num

lemma fee_of_rank_true {d : Recipe} (h : d.rank = true) :
    d.fee = d.η ^ 2 := by
  unfold Recipe.fee
  rw [if_pos h]

lemma fee_of_rank_false {d : Recipe} (h : d.rank = false) :
    d.fee = 1 := by
  unfold Recipe.fee
  rw [if_neg (by simp [h])]

lemma fee_le_one (d : Recipe) : d.fee ≤ 1 := by
  by_cases h : d.rank = true
  · rw [fee_of_rank_true h]
    nlinarith only [d.jitter, d.small]
  · have h' : d.rank = false := by
      cases hr : d.rank with
      | false => rfl
      | true => exact absurd hr h
    rw [fee_of_rank_false h']

lemma diag_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.diag d :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.1

lemma lin_nonneg (q : Strip) (d : Recipe) : 0 ≤ q.lin d :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.2.1

lemma cost_eq (q : Strip) (d : Recipe) :
    q.cost d = (d.N : ℝ) * q.diag d + q.lin d + d.fee :=
  (Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).2.2.2.2.2.2

lemma fee_le_slot_cost (q : Strip) (d : Recipe) :
    d.fee ≤ q.cost d := by
  rw [cost_eq]
  have hN : (0 : ℝ) ≤ (d.N : ℝ) * q.diag d :=
    mul_nonneg (by linarith only [d.casts]) (diag_nonneg q d)
  linarith only [hN, lin_nonneg q d]

lemma cost_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) : 0 ≤ L.cost := by
  have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
  rw [hcost_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  linarith only [fee_le_slot_cost (L.slot j) L.d,
    (fee_pos L.d).le]

lemma card_mul_fee_le_cost {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤
      L.cost := by
  have hcost_sum : L.cost = ∑ j, (L.slot j).cost L.d := rfl
  rw [hcost_sum]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (I × Bool)))
    (fun j _ => fee_le_slot_cost (L.slot j) L.d)
  have hsum_const :
      (∑ _j : I × Bool, L.d.fee) =
        ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [h, hsum_const]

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

lemma diagSq_le_card_cost_div {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (L.cost / (L.d.N : ℝ)) := by
  have hcauchy : (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (∑ j, (L.slot j).diag L.d) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (I × Bool))
      (fun _ => (1 : ℝ))
      (fun j => Real.sqrt ((L.slot j).diag L.d))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h
    refine h.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sq_sqrt (diag_nonneg _ _)]
  exact le_trans hcauchy
    (mul_le_mul_of_nonneg_left (sum_diag_le_cost_div L)
      (Nat.cast_nonneg _))

lemma diagSq_le_cost_sq_div {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) :
    (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
      L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee) := by
  have hfee := fee_pos L.d
  have hN : (0 : ℝ) < L.d.N := by
    have h := L.d.casts
    linarith only [h]
  have hcard_le : ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤
      L.cost / L.d.fee := by
    rw [le_div_iff₀ hfee]
    exact card_mul_fee_le_cost L
  have hcost_div_nonneg : (0 : ℝ) ≤ L.cost / (L.d.N : ℝ) :=
    div_nonneg (cost_nonneg L) hN.le
  have hstep : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        (L.cost / (L.d.N : ℝ)) ≤
      (L.cost / L.d.fee) * (L.cost / (L.d.N : ℝ)) :=
    mul_le_mul_of_nonneg_right hcard_le hcost_div_nonneg
  have heq : (L.cost / L.d.fee) * (L.cost / (L.d.N : ℝ)) =
      L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee) := by
    field_simp
  linarith only [diagSq_le_card_cost_div L, hstep, heq]

end ClosureHwCardFeeCostTradeoffAux

open ClosureHwCardFeeCostTradeoffAux in
theorem Conjectures.Bsd.ClosureHwCardFeeCostTradeoff : (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.fee ≤ L.cost ∧ 0 < L.d.fee ∧ L.d.fee ≤ 1 ∧ (L.d.rank = false → ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ L.cost) ∧ (L.d.rank = true → ((Finset.univ : Finset (I × Bool)).card : ℝ) * L.d.η ^ 2 ≤ L.cost) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (L.cost / (L.d.N : ℝ)) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee) ∧ (∀ θ : Nat.Primes → ℝ, ((Finset.univ : Finset (I × Bool)).card : ℝ) ≤ (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ) / L.d.fee) ∧ (Nonempty I → 2 * L.d.fee ≤ L.cost)) ∧ (∀ (S : Set Nat.Primes), Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (L.cost ^ 2 / ((L.d.N : ℝ) * L.d.fee))) := by
  refine ⟨?_, ?_⟩
  · intro I E _ _ L
    have hcard_fee := card_mul_fee_le_cost L
    refine ⟨hcard_fee, fee_pos L.d, fee_le_one L.d, ?_, ?_,
      diagSq_le_card_cost_div L, diagSq_le_cost_sq_div L, ?_, ?_⟩
    · intro hfalse
      rw [fee_of_rank_false hfalse, mul_one] at hcard_fee
      exact hcard_fee
    · intro htrue
      rw [fee_of_rank_true htrue] at hcard_fee
      exact hcard_fee
    · intro θ
      have herr_nonneg : (0 : ℝ) ≤ layoutError L θ :=
        (Conjectures.Bsd.ClosureHwRetErrorSignCases L θ).2.2.2.2.2.2.2.2.1
      have hfee := fee_pos L.d
      rw [le_div_iff₀ hfee]
      have heq : ((Finset.univ : Finset (I × Bool)).card : ℝ) *
            L.d.fee ≤ L.cost + layoutError L θ := by
        linarith only [hcard_fee, herr_nonneg]
      exact heq
    · intro hnonempty
      have hcard_ge : (2 : ℝ) ≤
          ((Finset.univ : Finset (I × Bool)).card : ℝ) := by
        have h1 : 1 ≤ (Finset.univ : Finset I).card :=
          Finset.card_pos.mpr
            ⟨Classical.choice hnonempty, Finset.mem_univ _⟩
        have h2 : (Finset.univ : Finset (I × Bool)).card =
            2 * (Finset.univ : Finset I).card := by
          rw [Finset.card_univ, Finset.card_univ, Fintype.card_prod,
            Fintype.card_bool]
          ring
        have h3 : 2 ≤ (Finset.univ : Finset (I × Bool)).card := by
          rw [h2]
          omega
        exact_mod_cast h3
      have h := mul_le_mul_of_nonneg_right hcard_ge
        (fee_pos L.d).le
      linarith only [h, hcard_fee]
  · intro S hKF
    obtain ⟨C, hC, hθ⟩ :=
      Conjectures.Bsd.ClosureHwBadPairDiagAbsorption S hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hlay⟩ := hθ θ
    refine ⟨R, hgauss, ?_⟩
    intro I E _ _ _ L hL χ
    have hreward := (hlay L hL χ).2.1
    have hcoeff_nonneg : (0 : ℝ) ≤
        2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 :=
        Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤ 2 * C *
          Real.exp ((logp L.ret.p + L.ret.gap) / 2) / Real.log 2 :=
        div_nonneg (by positivity) hlog2.le
      linarith only [hC, h1]
    have hlb := mul_le_mul_of_nonneg_left
      (diagSq_le_cost_sq_div L) hcoeff_nonneg
    linarith only [hreward, hlb]

import Mathlib
import Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily
import Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp
import Conjectures.Bsd.ClosureHwPairDiagCostReward
import Conjectures.Bsd.ClosureHwBadPairDecomposition

/- Sharpness of the `sqrt p` factor in the cover-to-cost
ratio: for `N = 1` layouts the optimal constant `A` in
`cover <= A sqrt p cost` lies between `1/1000` and `4/5`.
The lower bound is the two-slot spread family, whose cover
is at least `(sqrt p / 1000) cost` with positive cost; the
upper bound is the sharp cover estimate
`cover <= (2 exp (1/20) sqrt p / log 200) cost` together
with `exp (1/20) <= 2` and `log 200 >= 5`.  So the
`sqrt p` growth in the assembly constant is real and its
constant is pinned within a factor of `800`; removing
`sqrt p` would require a different reward estimate, not a
better cover bound.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwSqrtpCoverSharpAux

lemma exp_twentieth_le : Real.exp (1 / 20 : ℝ) ≤ 2 := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := half_le_logp ⟨2, Nat.prime_two⟩
    unfold logp at h
    exact h
  calc Real.exp (1 / 20 : ℝ) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.mpr (by linarith only [hlog2])
    _ = 2 := Real.exp_log (by norm_num)

lemma five_le_log200 : (5 : ℝ) ≤ Real.log 200 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : Real.exp 1 ≤ 14 / 5 := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith only [h]
  calc Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
    _ ≤ (14 / 5 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le he 5
    _ ≤ 200 := by norm_num

lemma sharp_coeff_le (p : Nat.Primes) :
    2 * Real.exp (1 / 20) * Real.sqrt (p.val : ℝ) /
        ((1 : ℝ) * Real.log 200) ≤
      (4 / 5) * Real.sqrt (p.val : ℝ) := by
  have hs : (0 : ℝ) ≤ Real.sqrt (p.val : ℝ) := Real.sqrt_nonneg _
  have hlog200 : (0 : ℝ) < Real.log 200 :=
    Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [exp_twentieth_le, five_le_log200, hs,
    mul_le_mul_of_nonneg_right exp_twentieth_le hs,
    mul_nonneg hs (Real.exp_pos (1 / 20 : ℝ)).le]

end ClosureHwSqrtpCoverSharpAux

open ClosureHwSqrtpCoverSharpAux in
theorem Conjectures.Bsd.ClosureHwSqrtpCoverSharp :
    (∀ (S : Set Nat.Primes) (p : Nat.Primes), p ∈ S → ∀ A : ℝ, (∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.ret.p = p → L.d.N = 1 → L.cover ≤ A * Real.sqrt (p.val : ℝ) * L.cost) → 1 / 1000 ≤ A) ∧ (∀ (S : Set Nat.Primes) (p : Nat.Primes), p ∈ S → ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.ret.p = p → L.d.N = 1 → L.cover ≤ (4 / 5) * Real.sqrt (p.val : ℝ) * L.cost) ∧ (∀ (S : Set Nat.Primes), (∃ p : Nat.Primes, p ∈ S) → ∀ A : ℝ, A < 1 / 1000 → ¬ ∀ (p : Nat.Primes), p ∈ S → ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → L.ret.p = p → L.d.N = 1 → L.cover ≤ A * Real.sqrt (p.val : ℝ) * L.cost) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S p hp A hA
    obtain ⟨L, hL, hretp, -, hN, -, -, -, hcost_pos,
      hcover_lower, -, -⟩ :=
      (Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily.1 S p hp)
    have hupper := hA L hL hretp hN
    have hs_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast p.property.pos
    have hle : (1 / 1000) * Real.sqrt (p.val : ℝ) * L.cost ≤
        A * Real.sqrt (p.val : ℝ) * L.cost :=
      hcover_lower.trans hupper
    have hpos : (0 : ℝ) < Real.sqrt (p.val : ℝ) * L.cost :=
      mul_pos hs_pos hcost_pos
    have h1 : (1 / 1000 : ℝ) * (Real.sqrt (p.val : ℝ) * L.cost) ≤
        A * (Real.sqrt (p.val : ℝ) * L.cost) := by
      linarith only [hle]
    exact le_of_mul_le_mul_right h1 hpos
  · intro S p hp I E _ _ _ L hL hretp hN
    have hsharp := (Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp
      L S hL).2.1
    rw [hretp, hN] at hsharp
    refine hsharp.trans ?_
    have hcost_nonneg : (0 : ℝ) ≤ L.cost := by
      have hdiag_sum := (Conjectures.Bsd.ClosureHwPairDiagCostReward.1
        L hL).1
      have hsum_nonneg : (0 : ℝ) ≤ ∑ j, (L.slot j).diag L.d :=
        Finset.sum_nonneg fun j _ =>
          ClosureHwBadPairDecompositionAux.diag_nonneg _ _
      rw [hN] at hdiag_sum
      simp only [Nat.cast_one, div_one] at hdiag_sum
      linarith only [hsum_nonneg, hdiag_sum]
    exact mul_le_mul_of_nonneg_right (sharp_coeff_le p)
      hcost_nonneg
  · intro S hS A hA hbound
    obtain ⟨p, hp⟩ := hS
    obtain ⟨L, hL, hretp, -, hN, -, -, -, hcost_pos,
      hcover_lower, -, -⟩ :=
      (Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily.1 S p hp)
    have hupper := hbound p hp L hL hretp hN
    have hs_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast p.property.pos
    have hle : (1 / 1000) * Real.sqrt (p.val : ℝ) * L.cost ≤
        A * Real.sqrt (p.val : ℝ) * L.cost :=
      hcover_lower.trans hupper
    have hpos : (0 : ℝ) < Real.sqrt (p.val : ℝ) * L.cost :=
      mul_pos hs_pos hcost_pos
    have h1 : (1 / 1000 : ℝ) * (Real.sqrt (p.val : ℝ) * L.cost) ≤
        A * (Real.sqrt (p.val : ℝ) * L.cost) := by
      linarith only [hle]
    have h2 := le_of_mul_le_mul_right h1 hpos
    linarith only [hA, h2]

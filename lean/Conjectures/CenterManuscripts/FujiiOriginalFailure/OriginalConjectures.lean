import Conjectures.CenterManuscripts.FujiiOriginalFailure.Basic
import Mathlib.Topology.Algebra.Order.Field

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Fujii


def originalPrimeSum (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime ∧ 2 < n then (-1 : ℝ) ^ ((n - 1) / 2) * K (x * n) else 0


theorem originalPrimeSum_eq_race (K : ℝ → ℝ) (x : ℝ) :
    originalPrimeSum K x = race K (1 / x) := by
  unfold originalPrimeSum race
  apply tsum_congr
  intro n
  by_cases hp : n.Prime ∧ 2 < n
  · have hodd : n % 2 = 1 := (hp.1.eq_two_or_odd.resolve_left (by omega))
    have hdiv : (n - 1) / 2 = n / 2 := by omega
    simp [hp, primeCoeff, ZMod.χ₄_eq_neg_one_pow hodd, hdiv, mul_comm]
  · simp [hp, primeCoeff]


theorem tendsto_inverseScale_iff {f : ℝ → ℝ} :
    Tendsto (fun x : ℝ ↦ f (1 / x)) (𝓝[>] 0) atBot ↔ Tendsto f atTop atBot := by
  constructor
  · intro h
    simpa [Function.comp_def, one_div] using h.comp tendsto_inv_atTop_nhdsGT_zero
  · intro h
    simpa [Function.comp_def, one_div] using h.comp tendsto_inv_nhdsGT_zero

end Fujii

import Conjectures.CenterManuscripts.FujiiOriginalFailure.FastFailure

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Filter
open scoped Topology

namespace FujiiPort

theorem exp_sum_eq_race (a x : ℝ) :
    (∑' p : ℕ,
      (if p.Prime ∧ 2 < p then ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) else 0)
        * Real.exp (-(((p : ℝ) * x) ^ a))) = Fujii.expRace a (1 / x) := by
  classical
  unfold Fujii.expRace Fujii.race Fujii.expKernel Fujii.primeCoeff
  apply tsum_congr
  intro p
  rw [div_div_eq_mul_div, div_one]

end FujiiPort


theorem Conjectures.CenterManuscripts.FujiiOriginalFailure : (by
  classical
  exact let c := fun p : ℕ => if p.Prime ∧ 2 < p then ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) else 0; let S := fun (a x : ℝ) => ∑' p : ℕ, c p * Real.exp (-(((p:ℝ)*x)^a)); ¬ Filter.Tendsto (S 45) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot) := by
  change ¬ Tendsto _ _ _
  simp_rw [FujiiPort.exp_sum_eq_race]
  exact fun h ↦ FujiiPort.expRace45_atBot_fails (Fujii.tendsto_inverseScale_iff.mp h)

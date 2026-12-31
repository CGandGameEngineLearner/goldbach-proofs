import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingBox
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.MovingType
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Primes
-- SPDX-License-Identifier: Apache-2.0

/-! Combination of the uniform separated-box estimate and Heath–Brown reduction. -/
noncomputable section
namespace MovingKloosterman
open Finset Bfi47
open scoped Classical

theorem full_type {ε A : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hA : 0 < A) :
    ∃ B_L B_P : ℝ, 1 ≤ B_L ∧ 1 ≤ B_P ∧
      RawMotion (fun X k => IsRough ⌊(Real.log X)^B_P⌋₊ k) ε A B_L := by
  let H : ℝ := ((12 * (⌈A+1⌉₊ + 2500) + ⌈A+1⌉₊ + 40 : ℕ) : ℝ)
  have hh : 1 ≤ H := by
    unfold H
    exact_mod_cast (by omega : (1:ℕ) ≤ 12 * (⌈A+1⌉₊ + 2500) + ⌈A+1⌉₊ + 40)
  let P := 4 * H + 20001
  have hP : 1 ≤ P := by unfold P; linarith only [hh]
  have hsep := moving_box hε hε' hh
  obtain ⟨B,hB,ht⟩ := moving_type_mask (fun X k => IsRough ⌊(Real.log X)^P⌋₊ k)
    ε (A+1) hε hε' (by positivity) ⟨4*H+450, by linarith only [hh], hsep⟩
  exact ⟨B+1,P,by linarith only [hB],hP,Mask.remove hε hε' hB ht⟩

theorem prime_distribution : PrimeEstimate :=
  moving_enough (fun _ hA => full_type (by norm_num) (by norm_num) hA)

end MovingKloosterman
end

import Conjectures.Erdos.P388.Part006
import Conjectures.Erdos.P388.Part018

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.EgyptianFractions.ReciprocalPhasePreparation
section FileReciprocalPhasePreparation
section
namespace OAI
noncomputable section

namespace Problem337

theorem reciprocal_second_derivative_comparison (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ 2 * U) :
    let k := hs.length + 2
    let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
    (k.factorial : ℝ) / (2 : ℝ) ^ (k + 1) * Λ ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ≤
      (k.factorial : ℝ) * Λ := by
  dsimp only
  have hpow : U ^ (-(((hs.length + 2 : ℕ) : ℝ) + 1)) = 1 / U ^ (hs.length + 2 + 1) := by
    rw [Real.rpow_neg hU.le]
    norm_cast
    simp only [one_div]
  rw [hpow]
  obtain ⟨hl, hu⟩ := reciprocal_forwardDifference_derivative_bounds 2 hs hhs Z hU hx hxend
  constructor
  · convert hl using 1
    rw [mul_pow]
    ring
  · convert hu using 1
    ring

theorem reciprocal_terminal_error_bound {U a b Λ : ℝ} (hU : 1 ≤ U)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hlower : a * U ^ (-(3 : ℝ) / 2) ≤ Λ)
    (hupper : Λ ≤ b * U ^ (-(2 : ℝ) / 5)) :
    U * Λ ^ ((1 : ℝ) / 2) + Λ ^ (-(1 : ℝ) / 2) + 1 ≤
      (b ^ ((1 : ℝ) / 2) + a ^ (-(1 : ℝ) / 2) + 1) * U ^ ((4 : ℝ) / 5) := by
  have hU0 : 0 < U := by linarith
  have hΛ : 0 < Λ := (mul_pos ha (Real.rpow_pos_of_pos hU0 _)).trans_le hlower
  have hroot := Real.rpow_le_rpow hΛ.le hupper (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow hb (by positivity), ← Real.rpow_mul hU0.le] at hroot
  norm_num at hroot
  have hfirst : U * Λ ^ ((1 : ℝ) / 2) ≤ b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    calc
      U * Λ ^ ((1 : ℝ) / 2) ≤ U * (b ^ ((1 : ℝ) / 2) * U ^ (-(1 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hroot) hU0.le
      _ = b ^ ((1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
        rw [mul_left_comm]
        congr 1
        calc
          U * U ^ (-(1 : ℝ) / 5) = U ^ (1 : ℝ) * U ^ (-(1 : ℝ) / 5) := by rw [Real.rpow_one]
          _ = U ^ ((1 : ℝ) + -(1 : ℝ) / 5) := (Real.rpow_add hU0 _ _).symm
          _ = U ^ ((4 : ℝ) / 5) := by norm_num
  have hinv := Real.rpow_le_rpow_of_nonpos
    (mul_pos ha (Real.rpow_pos_of_pos hU0 _)) hlower
    (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
  rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hU0.le] at hinv
  norm_num at hinv
  have hsecond : Λ ^ (-(1 : ℝ) / 2) ≤ a ^ (-(1 : ℝ) / 2) * U ^ ((4 : ℝ) / 5) := by
    simpa only [neg_div] using hinv.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by norm_num : (3 : ℝ) / 4 ≤ 4 / 5)) (by positivity))
  have hone : 1 ≤ U ^ ((4 : ℝ) / 5) := Real.one_le_rpow hU (by norm_num)
  nlinarith

theorem reciprocal_second_derivative_comparison_general (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 < h) (Z C : ℝ) {U x : ℝ}
    (hU : 0 < U) (hx : U ≤ x) (hxend : x + hs.sum ≤ C * U) :
    let k := hs.length + 2
    let Λ := |Z| * U ^ (-((k : ℝ) + 1)) * hs.prod
    (k.factorial : ℝ) / C ^ (k + 1) * Λ ≤
      |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ∧
    |iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x| ≤
      (k.factorial : ℝ) * Λ := by
  dsimp only
  have hpow : U ^ (-(((hs.length + 2 : ℕ) : ℝ) + 1)) = 1 / U ^ (hs.length + 2 + 1) := by
    rw [Real.rpow_neg hU.le]
    norm_cast
    simp only [one_div]
  rw [hpow]
  obtain ⟨hl, hu⟩ := reciprocal_forwardDifference_derivative_bounds_interval 2 hs hhs Z hU hx hxend
  constructor
  · convert hl using 1
    rw [mul_pow]
    ring
  · convert hu using 1
    ring

end Problem337

end

end OAI
end
end FileReciprocalPhasePreparation

-- OAI.NumberTheory.EgyptianFractions.ReciprocalPhaseRegularity
section FileReciprocalPhaseRegularity
section
namespace OAI
noncomputable section
open Set
open scoped ContDiff

namespace Problem337

theorem forwardDifference_iteratedDeriv_contDiffOn (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (iteratedDeriv k (forwardDifference hs f)) (Ioi 0) := by
  induction k with
  | zero => simpa using forwardDifference_contDiffOn hs hhs hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

theorem forwardDifference_iteratedDeriv_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs f))
      (iteratedDeriv (k + 1) (forwardDifference hs f) x) x := by
  rw [iteratedDeriv_succ]
  exact ((forwardDifference_iteratedDeriv_contDiffOn k hs hhs hf).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt

theorem reciprocal_forwardDifference_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv (k + 1) (forwardDifference hs (fun y => Z / y)) x) x := by
  apply forwardDifference_iteratedDeriv_hasDerivAt k hs hhs _ hx
  exact contDiffOn_const.div contDiffOn_id (fun y hy => ne_of_gt hy)

theorem reciprocal_forwardDifference_second_derivative_data (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (forwardDifference hs (fun y => Z / y))
      (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)) x) x ∧
    HasDerivAt (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x) x := by
  constructor
  · simpa using reciprocal_forwardDifference_hasDerivAt 0 hs hhs Z hx
  · exact reciprocal_forwardDifference_hasDerivAt 1 hs hhs Z hx

end Problem337

end

end OAI
end
end FileReciprocalPhaseRegularity

import Conjectures.Goldbach.Ogp06SquareMobius.Slices

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Exp.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! A finite local mass and a quadratic recursion give exponential tails. -/
noncomputable section
open Finset Filter
namespace OGP

theorem summable_tail {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (i : ℕ)
    (h : ∀ j, v (i+j+2) ≤ (v (j+1) + v j)/4) : Summable v := by
  let S (J : ℕ) := ∑ j ∈ range J, v j
  have hm : Monotone S := fun _ _ hab =>
    sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun j _ _ => hv j)
  refine summable_of_sum_range_le hv (c := 2*S (i+2)) ?_
  intro J
  have h1 : S J ≤ S (i+2+J) := hm (by omega)
  have h2 : (∑ j ∈ range J, v (j+1)) ≤ S (i+2+J) := by
    have ht := hm (show J+1 ≤ i+2+J by omega)
    unfold S at ht ⊢
    rw [sum_range_succ'] at ht
    exact le_trans (le_add_of_nonneg_right (hv 0)) ht
  have h3 : S (i+2+J) ≤ S (i+2) + ((∑ j ∈ range J, v (j+1)) + S J) / 4 := by
    unfold S
    rw [sum_range_add, ← sum_add_distrib, sum_div]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    rw [show i+2+j = i+j+2 by omega]
    exact h j
  change S J ≤ _
  linarith only [h1,h2,h3]

lemma exponential_of_local {p : ℕ} (hp : p.Prime) {W : ℕ → ℝ} (hW : Weight W)
    (hs : Summable (localW p W))
    (h : ∀ i j : ℕ, localW p W (i+j+2) ≤
      2 * localW p W (i+1) * localW p W (j+1) + 2 * localW p W i * localW p W j) :
    Exponential p W := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  obtain ⟨i,hi⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(8*p))))
  let δ := ((↑(i+2:ℕ):ℝ))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  let F (j : ℕ) := ((p:ℝ)^j)^δ
  have hm : Monotone F := fun _ _ hj =>
    Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ hp1 hj) hd.le
  have he (j : ℕ) : F (i+j+2) = p * F j := by
    unfold F
    rw [show i+j+2 = i+2+j by omega, pow_add,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hp0.le]
    unfold δ
    rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]
  have hx (r : ℕ) (hr : i ≤ r) : 2 * localW p W r * p ≤ 1/4 := by
    have hu := (lt_div_iff₀ (by positivity)).mp (hi r hr)
    linarith only [hu]
  have hnn := hW.local_pos p
  refine summable_tail (fun n => mul_nonneg (hnn n) (by positivity)) i ?_
  intro j
  change localW p W (i+j+2) * F (i+j+2) ≤ (localW p W (j+1) * F (j+1) + localW p W j * F j)/4
  have hf (n : ℕ) : 0 ≤ F n := by unfold F; positivity
  have aux (r s : ℕ) (hr : i ≤ r) (hs : j ≤ s) :
      2 * localW p W r * localW p W s * (p * F j) ≤ localW p W s * F s / 4 := by
    calc
      _ = (2 * localW p W r * p) * (localW p W s * F j) := by ring
      _ ≤ 1/4 * (localW p W s * F s) := mul_le_mul (hx _ hr)
        (mul_le_mul_of_nonneg_left (hm hs) (hnn s)) (mul_nonneg (hnn _) (hf _)) (by norm_num)
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_right (h i j) (hf _)) ?_
  rw [he, add_mul, add_div]
  exact add_le_add (aux _ _ (by omega) (by omega)) (aux _ _ le_rfl le_rfl)

end OGP

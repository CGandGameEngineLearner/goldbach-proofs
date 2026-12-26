import Conjectures.Goldbach.Ogp06SquareMobius.Slices

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Cut.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! Removing one Euler factor preserves both mean estimates. -/
noncomputable section
open Finset Filter
namespace OGP.Shift

variable {W : ℕ → ℝ} {p q : ℕ} {δ : ℝ}

def tail (p : ℕ) (W : ℕ → ℝ) (δ : ℝ) (j : ℕ) : ℝ :=
  localW p W j * ((p:ℝ)^j)^δ

lemma tail_pos (hW : Weight W) (p : ℕ) (δ : ℝ) (j : ℕ) : 0 ≤ tail p W δ j :=
  mul_nonneg (hW.local_pos _ _) (by positivity)

lemma local_le (hW : Weight W) (hp : p.Prime) (hd : 0 < δ) (j : ℕ) :
    localW p W j ≤ tail p W δ j :=
  le_mul_of_one_le_right (hW.local_pos _ _)
    (Real.one_le_rpow (one_le_pow₀ (by exact_mod_cast hp.one_le)) hd.le)

lemma cut_pos (hW : Weight W) (p n : ℕ) : 0 ≤ cut p W n := by
  unfold cut
  split
  · exact le_rfl
  · exact hW.pos _

lemma cut_le (hW : Weight W) (p n : ℕ) : cut p W n ≤ W n := by
  unfold cut
  split
  · exact hW.pos _
  · exact le_rfl

lemma cut_exp (hW : Weight W) (p : ℕ) (he : Exponential q W) :
    Exponential q (cut p W) := by
  obtain ⟨δ,hd,h⟩ := he
  refine ⟨δ,hd,Summable.of_nonneg_of_le ?_ ?_ h⟩
  · intro j
    exact mul_nonneg (div_nonneg (cut_pos hW p _) (by positivity)) (by positivity)
  · intro j
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (cut_le hW p _)
      (by positivity)) (by positivity)

lemma harmonic_cut (hW : Weight W) (hp : p.Prime) (he : Exponential p W) :
    Lower (cut p W) := by
  obtain ⟨δ,hd,ht⟩ := he
  let T := 1 + ∑' j, tail p W δ j
  have hT : 0 < T := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (tail_pos hW _ _))
  obtain ⟨D,hD,h⟩ := hW.lower
  refine ⟨D/T,by positivity,?_⟩
  filter_upwards [h] with X hx
  rw [div_mul_eq_mul_div,div_le_iff₀ hT,mul_comm _ T]
  refine hx.trans ?_
  rw [piece_sum hp (Subset.rfl : Icc 1 X ⊆ Icc 1 X)]
  have hsum : (∑ j ∈ range (X+1), localW p W j) ≤ T :=
    (sum_le_sum (fun j _ => local_le hW hp hd j)).trans
      ((Summable.sum_le_tsum _ (fun i _ => tail_pos hW _ _ i) ht).trans
        (le_add_of_nonneg_left one_pos.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (sum_nonneg fun i _ =>
    div_nonneg (cut_pos hW p i) (Nat.cast_nonneg i)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hsub : pieces X p j (Icc 1 X) ⊆ Icc 1 X :=
    (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.div_le_self _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => div_nonneg (cut_pos hW p n) (Nat.cast_nonneg n))) (hW.local_pos _ _))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hpm := (mem_filter.mp hm).2.1
  rw [hW.mul _ _ ((hp.coprime_iff_not_dvd.mpr hpm).pow_left _),Nat.cast_mul,Nat.cast_pow,
    localW,cut,ite_eq_right hpm,div_mul_div_comm]

theorem cut_weight (hW : Weight W) (hp : p.Prime) (he : Exponential p W) :
    Weight (cut p W) := by
  refine ⟨cut_pos hW p,by simp [cut],by simp [cut,hp.not_dvd_one,hW.one],?_,?_,
    harmonic_cut hW hp he⟩
  · intro m n h
    unfold cut
    simp only [hp.dvd_mul,hW.mul m n h]
    by_cases hm : p ∣ m <;> by_cases hn : p ∣ n <;> simp [hm,hn]
  · obtain ⟨C,hC,h⟩ := hW.upper
    exact ⟨C,hC,fun X => (sum_le_sum (fun n _ => cut_le hW p n)).trans (h X)⟩

end OGP.Shift

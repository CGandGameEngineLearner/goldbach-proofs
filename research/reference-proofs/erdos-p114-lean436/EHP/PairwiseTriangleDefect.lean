module

public import EHP.WeightedRootEnergy

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

theorem sum_offdiagonal_vectors {m : ℕ} (v : Fin m → ℂ) :
    (∑ i, ∑ j, if i = j then (0 : ℂ) else v i + v j) =
      ((2 * ((m : ℝ) - 1) : ℝ) : ℂ) * ∑ i, v i := by
  have he (i j : Fin m) :
      (if i = j then (0 : ℂ) else v i + v j) =
        (v i + v j) - (if i = j then 2 * v i else 0) := by
    split_ifs with h
    · subst j; ring
    · ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  push_cast
  ring

theorem sum_offdiagonal_norms {m : ℕ} (v : Fin m → ℂ) :
    (∑ i, ∑ j, ‖if i = j then (0 : ℂ) else v i + v j‖) =
      (∑ i, ∑ j, ‖v i + v j‖) - 2 * ∑ i, ‖v i‖ := by
  have he (i j : Fin m) :
      ‖if i = j then (0 : ℂ) else v i + v j‖ =
        ‖v i + v j‖ - (if i = j then 2 * ‖v i‖ else 0) := by
    split_ifs with h
    · subst j
      rw [norm_zero, ← two_smul ℝ (v i), norm_smul]
      norm_num
    · ring
  simp_rw [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]

/-- Decompose the triangle defect into all unordered pairs, expressed
as an ordered sum so repeated values and coincident points are retained. -/
theorem pairwise_triangle_defect {m : ℕ} (hm : 1 ≤ m) (v : Fin m → ℂ) :
    (∑ i, ∑ j, (‖v i‖ + ‖v j‖ - ‖v i + v j‖)) ≤
      2 * ((m : ℝ) - 1) * ((∑ i, ‖v i‖) - ‖∑ i, v i‖) := by
  have hn : 0 ≤ 2 * ((m : ℝ) - 1) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * ((m : ℤ) - 1))
  have h := norm_sum_le (Finset.univ : Finset (Fin m))
    (fun i => ∑ j, if i = j then (0 : ℂ) else v i + v j)
  have h' : ‖∑ i, ∑ j, if i = j then (0 : ℂ) else v i + v j‖ ≤
      ∑ i, ∑ j, ‖if i = j then (0 : ℂ) else v i + v j‖ := by
    exact h.trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
  rw [sum_offdiagonal_vectors, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hn, sum_offdiagonal_norms] at h'
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  nlinarith

theorem pairwise_root_defect {m : ℕ} (hm : 1 ≤ m) (ξ : Fin m → ℂ) (z : ℂ) :
    (∑ i, ∑ j, weightedRootDefect (![ξ i, ξ j] : Fin 2 → ℂ) (fun _ => 1) z) ≤
      2 * ((m : ℝ) - 1) * weightedRootDefect ξ (fun _ => 1) z := by
  simpa [weightedRootDefect, Fin.sum_univ_two] using
    pairwise_triangle_defect hm (fun i => 1 / (z - ξ i))

end EHP

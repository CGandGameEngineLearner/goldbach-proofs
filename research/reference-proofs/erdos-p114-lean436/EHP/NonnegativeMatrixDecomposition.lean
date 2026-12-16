module

public import EHP.NonnegativeCauchySum

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EHP

/-- Decompose a symmetric nonnegative matrix into its zero row and
the block with indices at least two, when the first row/column vanish. -/
theorem nonnegative_matrix_decomposition (w : ℕ → ℕ → ℝ)
    (hw : ∀ j k, 0 ≤ w j k) (hsym : ∀ j k, w j k = w k j)
    (h00 : w 0 0 = 0) (h1 : ∀ k, w 1 k = 0)
    (hr : Summable (w 0))
    (ht : Summable (fun jk : ℕ × ℕ => w (jk.1+2) (jk.2+2))) :
    Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) ∧
      (∑' jk : ℕ × ℕ, w jk.1 jk.2) =
        2*(∑' k, w 0 k)+(∑' jk : ℕ × ℕ, w (jk.1+2) (jk.2+2)) := by
  obtain ⟨htrow, htouter⟩ := (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mp ht
  have h01 : w 0 1 = 0 := by rw [hsym, h1]
  have hrall (j : ℕ) : Summable (w j) := by
    rcases j with _ | (_ | j)
    · exact hr
    · change Summable (fun k => w 1 k)
      simpa only [h1] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    · apply (summable_nat_add_iff 2).mp
      exact htrow j
  have hsplit (j : ℕ) : (∑' k, w (j+2) k) = w (j+2) 0+∑' k, w (j+2) (k+2) := by
    have hh := (hrall (j+2)).sum_add_tsum_nat_add 2
    have hj1 : w (j+2) 1 = 0 := by rw [hsym, h1]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hj1, add_zero] using hh.symm
  have hcol : Summable (fun j => w (j+2) 0) := by
    simpa only [hsym _ 0] using (summable_nat_add_iff 2).mpr hr
  have houter : Summable (fun j => ∑' k, w j k) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [hsplit] using hcol.add htouter
  have hsum : Summable (fun jk : ℕ × ℕ => w jk.1 jk.2) :=
    (summable_prod_of_nonneg (fun jk : ℕ × ℕ => hw _ _)).mpr ⟨hrall, houter⟩
  have hcolsum : (∑' j, w (j+2) 0) = ∑' j, w 0 j := by
    have hh := hr.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h00, h01, add_zero, zero_add] at hh
    simpa only [hsym _ 0] using hh
  have ho := houter.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h1, tsum_zero,
    zero_add, add_zero, hsplit] at ho
  rw [hcol.tsum_add htouter, hcolsum] at ho
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, ht.tsum_prod]
  linarith only [ho]

end EHP

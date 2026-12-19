import Erdos963NearLog
import Erdos963Fourteen

/-! Affinely dissociated subsets of finite real sets, using their integer
subset-sum models. All subsets in the conclusions are sets of actual reals. -/

namespace Erdos963.OrderedAffine

/-- On each cardinality layer, the subset sum is injective. -/
def RealAffineSet (D : Finset ℝ) : Prop :=
  ∀ B ⊆ D, ∀ C ⊆ D, B.card = C.card → (∑ b ∈ B, b) = (∑ c ∈ C, c) → B = C

/-- A finite extraction theorem on integers transfers with the same two
cardinalities to real numbers. -/
theorem real_affine_extraction_of_integer {n k : ℕ}
    (hInt : ∀ S : Finset ℤ, S.card = n → ∃ D ⊆ S, D.card = k ∧ IntegerAffineSet D)
    (A : Finset ℝ) (hA : A.card = n) : ∃ D ⊆ A, D.card = k ∧ RealAffineSet D := by
  classical
  obtain ⟨g, hg, hsum⟩ := Erdos.Problem963.exists_integer_subset_sum_model A
  let e : A ↪ ℤ := ⟨g, hg⟩
  let v : A ↪ ℝ := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨D, hD, hcard, hAffine⟩ := hInt (Finset.univ.map e) (by simpa using hA)
  obtain ⟨T, _, rfl⟩ := Finset.subset_map_iff.mp hD
  refine ⟨T.map v, ?_, by simpa using hcard, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact i.property
  · intro B hB C hC hsize heq
    obtain ⟨U, hU, rfl⟩ := Finset.subset_map_iff.mp hB
    obtain ⟨V, hV, rfl⟩ := Finset.subset_map_iff.mp hC
    apply congrArg (Finset.map v)
    apply Finset.map_injective e
    apply hAffine _ (Finset.map_subset_map.mpr hU) _ (Finset.map_subset_map.mpr hV)
    · simpa using hsize
    · have hreal : Erdos.Problem963.subsetSum A U = Erdos.Problem963.subsetSum A V := by
        simpa [Erdos.Problem963.subsetSum, v] using heq
      simpa [e] using (hsum U V).mp hreal

theorem eight_reals_affine_five_set (A : Finset ℝ) (hA : A.card = 8) :
    ∃ D ⊆ A, D.card = 5 ∧ RealAffineSet D :=
  real_affine_extraction_of_integer eight_integers_affine_five_set A hA

theorem fourteen_reals_affine_six_set (A : Finset ℝ) (hA : A.card = 14) :
    ∃ D ⊆ A, D.card = 6 ∧ RealAffineSet D :=
  real_affine_extraction_of_integer fourteen_integers_affine_six_set A hA

#print axioms eight_reals_affine_five_set
#print axioms fourteen_reals_affine_six_set

end Erdos963.OrderedAffine

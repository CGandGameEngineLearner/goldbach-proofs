import Conjectures.TriangleLogSaving.Gr07.Alt

-- Adapted from our GB04 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

-- A left endpoint determines the first discrepancy of two finite coefficient lists.
def evalC (P C : Finset ℤ) (v : ℤ → ℝ) (z : ℤ) := ∑ j ∈ C, v j * sumInd P (z-j)
private lemma extend {C T : Finset ℤ} (hc : C ⊆ T)
    (P : Finset ℤ) (f : ℤ → ℝ) (z : ℤ) :
    evalC P C f z = ∑ j ∈ T, (if j ∈ C then f j else 0) * sumInd P (z-j) := by
  simp only [ite_mul,zero_mul,←sum_filter]
  rw [show T.filter (· ∈ C) = C by ext x; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => hc h)]
  rfl
theorem rigid {P C D : Finset ℤ} (hp : P.Nonempty)
    {f g : ℤ → ℝ} (h : ∀ z, evalC P C f z = evalC P D g z)
    (j : ℤ) : (if j ∈ C then f j else 0) = (if j ∈ D then g j else 0) := by
  let T := C ∪ D
  let d (j : ℤ) := (if j ∈ C then f j else 0) - (if j ∈ D then g j else 0)
  have he (z : ℤ) : (∑ j ∈ T, d j * sumInd P (z-j)) = 0 := by
    simp only [d, sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (((extend (T:=T) subset_union_left P f z).symm.trans (h z)).trans
      (extend subset_union_right P g z))
  by_contra ha
  have hj : j ∈ T := by
    by_contra h'
    simp [T] at h'
    simp [h'.1,h'.2] at ha
  let A := T.filter fun i => d i ≠ 0
  have hn : A.Nonempty := ⟨j,mem_filter.mpr ⟨hj,sub_ne_zero.mpr ha⟩⟩
  let a := A.min' hn
  let p := P.min' hp
  obtain ⟨hat,haz⟩ := mem_filter.mp (show a ∈ A from min'_mem _ _)
  specialize he (a+p)
  have side (i : ℤ) (hi : i ∈ T) (hne : i ≠ a) : d i * sumInd P (a+p-i) = 0 := by
    by_cases h0 : d i = 0
    · rw [h0,zero_mul]
    have al : a ≤ i := min'_le _ _ (mem_filter.mpr ⟨hi,h0⟩)
    have bad : a+p-i ∉ P := fun e =>
      have : p ≤ a+p-i := min'_le _ _ e
      by omega
    simp [sumInd,bad]
  rw [sum_eq_single_of_mem a hat side] at he
  simp [sumInd,show p ∈ P from min'_mem _ _] at he
  exact haz he

end OrbitH

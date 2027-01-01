
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.GeoCorr.IteratedHecke
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NormNum

/-! Closed paths, powers on a graph component, and independent sheets. -/
noncomputable section
namespace LFInfra.GeoCorr

namespace Span
variable {X U R : Type*} [DecidableEq X] [Fintype X] [Fintype U] [Semiring R]
    (A : Span X X U) (w : U → R)

def matrix : Matrix X X R := Matrix.of (A.kernel w)

theorem closed_paths :
    ∑ x, (A.comp A).kernel (A.weights A w w) x x = (A.matrix w ^ 2).trace := by
  rw [pow_two, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact A.kernel_mul A w w i i
end Span

namespace Collision
abbrev X := Fin 2
abbrev U := Fin 3

/-- A loop of weight two at 0 and a weighted transposition. -/
def edges : Span X X U :=
  ⟨fun i => if i = 2 then 1 else 0, fun i => if i = 1 then 1 else 0⟩

def weight (i : U) : ℚ := if i = 0 then 2 else if i = 1 then 1 else 3

theorem collision : ¬Function.Injective edges.p ∧ ¬Function.Injective edges.q :=
  ⟨fun h => absurd (h (show edges.p 0 = edges.p 1 by decide)) (by decide),
   fun h => absurd (h (show edges.q 0 = edges.q 2 by decide)) (by decide)⟩

def T := edges.matrix weight

/-- The permutation part, retaining its original one-dimensional fiber maps. -/
def F := edges.matrix (fun i => if i = 0 then 0 else weight i)

def independent : ℚ := ∑ i, weight i ^ 2

theorem noncommuting : T * F ≠ F * T := by
  intro e
  have h := congrArg (fun A : Matrix X X ℚ => A 0 1) e
  norm_num [T, F, Span.matrix, Span.kernel, edges, weight, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three] at h

theorem values : (T ^ 2).trace = 10 ∧ (F ^ 2).trace = 6 ∧ independent = 14 := by
  norm_num [T, F, independent, Matrix.trace_fin_two, pow_two, Span.matrix, Span.kernel,
    edges, weight, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

theorem distinct :
    (T ^ 2).trace ≠ (F ^ 2).trace ∧ (F ^ 2).trace ≠ independent ∧
      independent ≠ (T ^ 2).trace := by
  rw [values.1, values.2.1, values.2.2]
  norm_num

theorem closed_value :
    ∑ x, (edges.comp edges).kernel (edges.weights edges weight weight) x x = 10 :=
  (edges.closed_paths weight).trans values.1

/-- If one instead squares the individual sparse operators, the two open
arrows have zero square and only the loop contributes. -/
def sparseSquare : ℚ :=
  ∑ i, ((edges.matrix (fun j => if j = i then weight j else 0)) ^ 2).trace

theorem sparse_value : sparseSquare = 4 := by
  norm_num [sparseSquare, Matrix.trace_fin_two, pow_two, Span.matrix, Span.kernel,
    edges, weight, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

end Collision

namespace Sheets
variable {I K : Type*} [Fintype I] [Field K] [DecidableEq K]

def width (t : I → K) : ℕ := (Finset.univ.filter fun i => t i ≠ 0).card

theorem budget {t : I → K} {d : I → ℕ}
    (zero : ∀ i, d i = 0 → t i = 0) : width t ≤ ∑ i, d i := by
  rw [width, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · next h => exact Nat.one_le_iff_ne_zero.mpr (mt (zero i) h)
  · exact Nat.zero_le _

theorem support_width {V : I → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (A : ∀ i, Module.End K (V i)) {t : I → K} {n : ℕ}
    (first : ∀ i, LinearMap.trace K _ (A i) = t i)
    (total : ∑ i, Module.finrank K (V i) = n) : width t ≤ n := by
  rw [← total]
  apply budget
  intro i h
  have := Module.finrank_zero_iff.mp h
  have hz : A i = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [← first, hz, map_zero]

structure Realization (t : I → K) (n : ℕ) where
  rank : I → ℕ
  matrix : ∀ i, Matrix (Fin (rank i)) (Fin (rank i)) K
  total : ∑ i, rank i = n
  first : ∀ i, (matrix i).trace = t i

theorem necessary {t : I → K} {n : ℕ} (A : Realization t n) : width t ≤ n := by
  rw [← A.total]
  apply budget
  intro i h
  rw [← A.first, Matrix.trace]
  have : IsEmpty (Fin (A.rank i)) := h.symm ▸ (inferInstance : IsEmpty (Fin 0))
  exact Fintype.sum_empty _

def four : Fin 4 → ℚ := fun _ => 1

theorem width_four : width four = 4 := by simp [width, four]

theorem no_rank_two : ¬Nonempty (Realization four 2) := by
  rintro ⟨A⟩
  have h := necessary A
  rw [width_four] at h
  exact absurd h (by decide)

end Sheets
end LFInfra.GeoCorr

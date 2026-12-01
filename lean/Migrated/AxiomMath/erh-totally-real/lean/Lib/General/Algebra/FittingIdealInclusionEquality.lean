import Lib.General.Algebra.FittingIdealOfModule
import Lib.General.Algebra.LengthOverFiniteFree

/-!
# Inclusion of a Fitting ideal in a principal ideal, and equality by counting

Let `O` be a discrete valuation ring, `R` an `O`-algebra that is finite free over `O`, and `M` an
`R`-module with a square presentation. If `Fitt_R(M) ⊆ (θ)` and `M` has the same finite `O`-length
as `R / (θ)`, then `Fitt_R(M) = (θ)`.

* `New.Selmer.length_eq_length_quotient_span_det`: a module with square presentation matrix `A`
  has the `O`-length of `R / (det A)`.
* `New.Selmer.fitt_eq_span_of_le_of_length_eq`: the statement above.

## Relation to the literature

This is the argument "inclusion implies equality" of Dasgupta–Kakde (On the Brumer–Stark
conjecture, Ann. of Math. 197 (2023), §2.3 and the proof of Theorem 3.3 from the inclusion
`Fitt(∇) ⊆ (Θ^#)`) and of Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399, Lemma 2.6 and the proof
of Theorem 2.7): the inclusion comes from Ribet's method, the equality of orders from the analytic
class number formula.
-/

namespace New.Selmer

open Matrix Module Submodule

variable {O : Type} [CommRing O] [New.DVR O] {R : Type} [CommRing R] [Algebra O R]
  [Module.Free O R] [Module.Finite O R] {M : Type} [AddCommGroup M] [Module R M] [Module O M]
  [IsScalarTower O R M]

/-- A module with a square presentation — generators `φ` whose relations are the row space of a
square matrix `A` — has the same `O`-length as `R / (det A)`. -/
theorem length_eq_length_quotient_span_det {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → M)
    (hφ : span R (Set.range φ) = ⊤) (A : Matrix ι ι R)
    (hA : relations R φ = span R (Set.range fun i : ι ↦ A i)) :
    length O M = length O (R ⧸ Ideal.span {A.det}) := by
  have h_range : LinearMap.range (toLin' Aᵀ) = relations R φ := by
    rw [hA, Matrix.toLin'_apply', Matrix.range_mulVecLin]
    rfl
  have h_surj : Function.Surjective (Fintype.linearCombination R φ) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hφ]
  let e : ((ι → R) ⧸ LinearMap.range (toLin' Aᵀ)) ≃ₗ[R] M :=
    (Submodule.quotEquivOfEq _ _ h_range).trans
      ((Fintype.linearCombination R φ).quotKerEquivOfSurjective h_surj)
  rw [← (e.restrictScalars O).length_eq, length_quotient_range_toLin'_eq_length_quotient_span_det,
    Matrix.det_transpose]

/-- **Inclusion and equal length imply equality, for a Fitting ideal.** If `M` has a square
presentation, `Fitt_R(M) ⊆ (θ)`, and `M` has the same finite `O`-length as `R / (θ)`, then
`Fitt_R(M) = (θ)`. -/
theorem fitt_eq_span_of_le_of_length_eq [Module.Finite R M] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → M) (hφ : span R (Set.range φ) = ⊤) (A : Matrix ι ι R)
    (hA : relations R φ = span R (Set.range fun i : ι ↦ A i)) (θ : R)
    (hle : fitt R M ≤ Ideal.span {θ}) (hfin : length O (R ⧸ Ideal.span {θ}) ≠ ⊤)
    (hlen : length O M = length O (R ⧸ Ideal.span {θ})) :
    fitt R M = Ideal.span {θ} := by
  have h_fitt : fitt R M = Ideal.span {A.det} := fitt_eq_span_det φ hφ A hA
  rw [h_fitt] at hle ⊢
  refine New.span_singleton_eq_of_mem_of_length_eq (O := O)
    (hle (Ideal.subset_span (Set.mem_singleton _))) hfin ?_
  rw [← length_eq_length_quotient_span_det φ hφ A hA, hlen]

end New.Selmer

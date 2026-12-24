import Mathlib
open scoped BigOperators
namespace Dot1Sha.FiniteTable
variable {R B O ι : Type*} [CommRing R] [CommRing B] [CommRing O]
  [Algebra R B] [Fintype ι]
theorem span_columns (t : O →+* B) (b : Module.Basis ι ℤ O) :
    Submodule.span R (Set.range t) =
      Submodule.span R (Set.range fun i => t (b i)) := by
  classical
  let D : Submodule R B := Submodule.span R (Set.range fun i => t (b i))
  change Submodule.span R (Set.range t) = D
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    apply D.sum_mem
    intro i _
    rw [map_zsmul]
    have hbi : t (b i) ∈ D := Submodule.subset_span ⟨i, rfl⟩
    exact D.toAddSubgroup.zsmul_mem hbi _
  · change Submodule.span R (Set.range fun i => t (b i)) ≤ _
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨b i, rfl⟩
theorem adjoin_columns (t : O →+* B) (b : Module.Basis ι ℤ O) :
    (Algebra.adjoin R (Set.range t)).toSubmodule =
      Submodule.span R (Set.range fun i => t (b i)) := by
  have hmul : Submonoid.closure (Set.range t) = t.range.toSubmonoid :=
    Submonoid.closure_eq t.range.toSubmonoid
  rw [Algebra.adjoin_eq_span, hmul] <;> exact span_columns t b
theorem finite_columns (t : O →+* B) (b : Module.Basis ι ℤ O) :
    Module.Finite R (Algebra.adjoin R (Set.range t)) := by
  let A := Algebra.adjoin R (Set.range t)
  have hfg : A.toSubmodule.FG := by
    change (Algebra.adjoin R (Set.range t)).toSubmodule.FG
    rw [adjoin_columns t b]
    exact Submodule.fg_span (Set.finite_range _)
  letI : Module.Finite R A.toSubmodule := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv A.toSubmoduleEquiv
end Dot1Sha.FiniteTable

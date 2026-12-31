import Mathlib

namespace GD

theorem legRange {k L Ω : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed L]
    [Field Ω] [Algebra k Ω] (t : L) (u : L →ₐ[k] Ω) (z : Ω)
    (hz : IsAlgebraic (Algebra.adjoin k {u t}) z) : ∃ a, u a = z := by
  haveI : IsAlgClosed u.fieldRange :=
    IsAlgClosed.of_ringEquiv L u.fieldRange u.equivFieldRange.toRingEquiv
  have hle : Algebra.adjoin k {u t} ≤ u.fieldRange.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨t, rfl⟩)
  have hm : z ∈ algebraicClosure u.fieldRange Ω :=
    mem_algebraicClosure_iff.mpr (hz.tower_top_of_subalgebra_le hle)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure u.fieldRange Ω),
    IntermediateField.mem_bot] at hm
  obtain ⟨a, rfl⟩ := hm
  exact a.property

end GD

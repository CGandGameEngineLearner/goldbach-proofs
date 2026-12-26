import Conjectures.TriangleLogSaving.Ou02.Counts
import Conjectures.TriangleLogSaving.Ou02.Positive
import Conjectures.TriangleLogSaving.Ou02.Obstruction
import Conjectures.TriangleLogSaving.Ou02.Legal
import Conjectures.TriangleLogSaving.Ou02.PositiveMass

namespace OU02
open Finset
open scoped Classical

theorem admitted : winners ⊆ fixes := by
  intro C h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨mem_powerset.mpr (winner_sub hk), winner_small hk,
    Lower.winner_ok hk, winner_out hk, Lower.winner_free hk, winner_double hk⟩

theorem classify_fixes
    (necessary : ∀ {C}, C ∈ fixes → (∀ i : ℕ, i < 2 → ∑ x ∈ C, weight i x ≠ 0) →
      mark C ∈ tops) :
    fixes = winners := by
  apply Subset.antisymm _ admitted
  intro C h
  exact into_winners (necessary h (obstruction h))

end OU02

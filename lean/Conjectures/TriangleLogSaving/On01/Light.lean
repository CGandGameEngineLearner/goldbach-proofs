import Conjectures.TriangleLogSaving.Of04.Masks

namespace ON01
open OA07Frame OF02Frame OF05 OF04 Finset

/-- Two different candidates fail in patterns with the same key, or just
    with the same erased row, depending on the requested comparison. -/
def Common (same : Bool) (H : Finset (Finset ℕ)) : Prop :=
  ∃ x ∈ candidates false, ∃ y ∈ candidates false,
    x ≠ y ∧ H = {pairSet x,pairSet y} ∧
    ∃ p ∈ patterns, ∃ q ∈ patterns,
      (if same then OF05.key p = OF05.key q else p.er = q.er) ∧
      miss false p x = true ∧ miss false q y = true

lemma key_inj {p q : Pattern} (hp : p ∈ patterns) (hq : q ∈ patterns)
    (eq : OF05.key p = OF05.key q) : p = q := by
  have nd : (patterns.map OF05.key).Nodup := by decide +kernel
  exact List.inj_on_of_nodup_map nd hp hq eq

end ON01

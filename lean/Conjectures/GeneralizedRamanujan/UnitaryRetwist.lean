import Mathlib

/-!
Volume 4, C3 (EDGE-Public paper `04-temperedness`, L334), step unitary retwist:
relative compactness of the closure of the range of a family `a : X → ℂ` is preserved
when it is multiplied pointwise by an arbitrary family `u : X → ℂ` of modulus one
factors (no continuity of `u` is assumed, and `X` may be infinite).
See https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L334
-/

theorem Conjectures.GeneralizedRamanujan.UnitaryRetwist : (by
  classical
  exact ∀ (X : Type) (a u : X → ℂ), IsCompact (closure (Set.range a)) → (∀ x, ‖u x‖=1) → IsCompact (closure (Set.range fun x => u x*a x))) := by
  intro X a u hK hu
  -- the unit circle in ℂ is compact
  have hC : IsCompact {z : ℂ | ‖z‖ = 1} := by
    have hcl : IsClosed {z : ℂ | ‖z‖ = 1} :=
      isClosed_eq (continuous_norm) continuous_const
    have hsub : {z : ℂ | ‖z‖ = 1} ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_eq hz
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hcl hsub
  -- the product of the circle with the compact closure of `range a` is compact
  have hCK : IsCompact (({z : ℂ | ‖z‖ = 1}) ×ˢ closure (Set.range a)) := hC.prod hK
  -- hence its image under multiplication is compact
  have hmul : IsCompact ((fun p : ℂ × ℂ => p.1 * p.2) '' (({z : ℂ | ‖z‖ = 1}) ×ˢ closure (Set.range a))) :=
    hCK.image continuous_mul
  -- and the closure of the twisted range sits inside this compact set
  have hsub : closure (Set.range (fun x => u x * a x)) ⊆
      (fun p : ℂ × ℂ => p.1 * p.2) '' (({z : ℂ | ‖z‖ = 1}) ×ˢ closure (Set.range a)) := by
    refine closure_minimal ?_ hmul.isClosed
    rintro _ ⟨x, rfl⟩
    exact ⟨(u x, a x), ⟨hu x, subset_closure ⟨x, rfl⟩⟩, rfl⟩
  exact hmul.of_isClosed_subset isClosed_closure hsub

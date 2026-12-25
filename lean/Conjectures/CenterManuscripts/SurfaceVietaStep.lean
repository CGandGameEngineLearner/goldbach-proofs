import Mathlib

theorem Conjectures.CenterManuscripts.SurfaceVietaStep : (
by
  classical
  exact ∀ (R : Type) [CommRing R] (k a b c u v w : R), let f := fun x => x^2+v^2+w^2-k*x*v*w-a*x-b*v-c*w; let s := fun x => k*v*w+a-x; s (s u) = u ∧ f (s u) = f u ∧ u*s u = v^2+w^2-b*v-c*w-f u
) := by
  intro R inst k a b c u v w
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

module

public import Conjectures.Erdos173.FinalAssembly

/-!
# Erdős Problem 173

*Reference:* [erdosproblems.com/173](https://www.erdosproblems.com/173)

In any 2-colouring of the plane, all but at most one triangle (up to congruence) have a
monochromatic congruent copy.

This file is the task-level wrapper for the complete formalization in
`Conjectures.Erdos173.FinalAssembly`, a port of the Palomar proof
`PALOMAR-2026-10-19-000008`.
-/

@[expose] public section

open Affine
open scoped Congruent EuclideanGeometry

namespace Erdos173

/-- The Euclidean plane, as in `formal-conjectures`. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- In any 2-colouring of the plane, for all but at most one triangle `T` (up to
congruence), there is a monochromatic congruent copy of `T`. -/
theorem erdos_173 : ∀ (c : ℝ² → Fin 2) (T₁ T₂ : Triangle ℝ ℝ²),
    ¬ HasMonochromaticCopy c T₁ → ¬ HasMonochromaticCopy c T₂ →
      ∃ σ : Equiv.Perm (Fin 3), T₁.points ∘ σ ≅ T₂.points :=
  erdos_173_proved

/-- Shader's theorem: every right-angled triangle has a monochromatic congruent copy. -/
theorem erdos_173_right_triangle (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²)
    (hT : ∠ (T.points 0) (T.points 1) (T.points 2) = Real.pi / 2) :
    HasMonochromaticCopy c T :=
  right_triangle_proved c T hT

/-- The exceptional triangle can exist: alternating half-open strips avoid an
equilateral triangle of side one. -/
theorem erdos_173_equilateral_exception : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),
    dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧
    dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧
    ¬ HasMonochromaticCopy c T :=
  equilateral_exception_proved

end Erdos173

/-- The exact declaration expected by the frozen task L-erdos-p173. -/
theorem Conjectures.Erdos.P173 :
    ((
open scoped Classical in
letI := Classical.propDecidable;
open Affine in
open scoped Congruent EuclideanGeometry in
let HasMonochromaticCopy (c : (EuclideanSpace ℝ (Fin 2)) → Fin 2) (T : Triangle ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ T' : Triangle ℝ (EuclideanSpace ℝ (Fin 2)), (T'.points ≅ T.points) ∧ ∃ i, ∀ j, c (T'.points j) = i;
∀ (c : (EuclideanSpace ℝ (Fin 2)) → Fin 2) (T₁ T₂ : Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
    ¬ HasMonochromaticCopy c T₁ → ¬ HasMonochromaticCopy c T₂ →
      ∃ σ : Equiv.Perm (Fin 3), T₁.points ∘ σ ≅ T₂.points
) ) :=
  Erdos173.erdos_173

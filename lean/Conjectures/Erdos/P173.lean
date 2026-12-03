import Conjectures.Erdos173.FinalAssembly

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
)) :=
  Erdos173.erdos_173_proved

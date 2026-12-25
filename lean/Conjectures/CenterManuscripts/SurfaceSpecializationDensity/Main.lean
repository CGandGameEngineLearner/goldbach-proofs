import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Spec

/-!
# Main reduction: `SurfaceCore.Thm21` implies the task statement

(a) is `Good.encode`; (b) is `density` applied to `specData_nonempty`.
-/

namespace SurfaceSpecializationDensity

/-- The task statement, verbatim. -/
def TaskProp : Prop :=
  ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧ let f := fun (e : ℕ) (x y z : Polynomial ℤ) => MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom ℤ)) ![(e : Polynomial ℤ),x,y,z] P = 0; ∀ e : ℕ, (W e ↔ ∃ x y z, f e x y z) ∧ ∀ a : ℤ, let Z := fun p : Fin 3 → ℚ => MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (a:ℚ)) ![(e:ℚ),p 0,p 1,p 2] P = 0; ∀ g : MvPolynomial (Fin 3) ℚ, (∀ p : Fin 3 → ℤ, Z (fun i => (p i : ℚ)) → MvPolynomial.eval (fun i => (p i : ℚ)) g = 0) → ∀ p, Z p → MvPolynomial.eval p g = 0

theorem task_of_thm21 (h : SurfaceCore.Thm21) : TaskProp := by
  intro W hW
  obtain ⟨D, hD⟩ := h W hW.1
  refine ⟨D.P, hD.deg3, ?_⟩
  intro f e
  refine ⟨hD.encode e, ?_⟩
  intro a Z g hg p hp
  obtain ⟨S⟩ := specData_nonempty D hD e a
  exact density S g hg p hp

end SurfaceSpecializationDensity

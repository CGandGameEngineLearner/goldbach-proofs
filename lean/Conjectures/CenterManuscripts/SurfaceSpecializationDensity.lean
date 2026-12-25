import Mathlib
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.Main
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.Final

theorem Conjectures.CenterManuscripts.SurfaceSpecializationDensity : (
by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧ let f := fun (e : ℕ) (x y z : Polynomial ℤ) => MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom ℤ)) ![(e : Polynomial ℤ),x,y,z] P = 0; ∀ e : ℕ, (W e ↔ ∃ x y z, f e x y z) ∧ ∀ a : ℤ, let Z := fun p : Fin 3 → ℚ => MvPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (a:ℚ)) ![(e:ℚ),p 0,p 1,p 2] P = 0; ∀ g : MvPolynomial (Fin 3) ℚ, (∀ p : Fin 3 → ℤ, Z (fun i => (p i : ℚ)) → MvPolynomial.eval (fun i => (p i : ℚ)) g = 0) → ∀ p, Z p → MvPolynomial.eval p g = 0
) :=
  SurfaceSpecializationDensity.task_of_thm21 SurfaceCore.thm21

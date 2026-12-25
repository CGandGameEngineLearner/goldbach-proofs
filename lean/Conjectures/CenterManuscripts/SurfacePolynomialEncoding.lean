import Mathlib
import Conjectures.CenterManuscripts.SurfacePolynomialEncoding.Transfer
import Conjectures.CenterManuscripts.SurfacePolynomialEncoding.SurfaceCore.Final

-- Adapter: if SurfaceCore.Thm21 is the field form, use task_of_field; if it is the full
-- form (Body for every r.e. W), use task_of_full; otherwise add a bridge in Transfer.lean.
theorem Conjectures.CenterManuscripts.SurfacePolynomialEncoding : (
by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ P : MvPolynomial (Fin 4) (Polynomial ℤ), P.totalDegree = 3 ∧ ∀ (R : Type) [CommRing R] [CharZero R], let f := fun (e : ℕ) (x y z : Polynomial R) => MvPolynomial.eval₂ (Polynomial.mapRingHom (Int.castRingHom R)) ![(e : Polynomial R),x,y,z] P = 0; ∀ e : ℕ, (W e ↔ ∃ x y z : Polynomial R, f e x y z) ∧ (IsDomain R → ∀ x y z : Polynomial R, f e x y z → ∀ u ∈ ({x,y,z} : Set (Polynomial R)), ∃ h : Polynomial ℤ, Polynomial.map (Int.castRingHom R) h = u)
) :=
  SurfacePolynomialEncoding.task_of_field (SurfaceCore.thm21Field_of SurfaceCore.thm21)

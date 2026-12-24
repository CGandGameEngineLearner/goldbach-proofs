import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions.VariableChange

/- Use the public affine change-of-variables equivalence from
MazurCompositeExclusions.VariableChange. Base extension and passage
to a minimal model both preserve the exact order, for every prime. -/
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

theorem padicMinimalTransport (p : ℕ) [Fact p.Prime]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point) :
    ∃ (W : WeierstrassCurve (Padic p)) (_ : W.IsElliptic) (_ : W.IsMinimal (PadicInt p))
      (R : W.toAffine.Point), addOrderOf R = addOrderOf P ∧ W.j = algebraMap ℚ (Padic p) E.j ∧
      (¬ p ∣ E.j.den → ‖W.j‖ ≤ 1) := by
  classical
  let f := Algebra.ofId ℚ (Padic p)
  let U := E.map (algebraMap ℚ (Padic p))
  let Q : U.toAffine.Point := Point.map (W' := E.toAffine) f P
  have hQ : addOrderOf Q = addOrderOf P :=
    addOrderOf_injective (Point.map (W' := E.toAffine) f) (Point.map_injective f) P
  obtain ⟨C,hC⟩ := U.exists_isMinimal (PadicInt p)
  let e := (Point.equivVariableChange U C).symm
  have hj : (C • U).j = algebraMap ℚ (Padic p) E.j :=
    (variableChange_j U C).trans (map_j E _)
  refine ⟨C • U,inferInstance,hC,e Q,?_,hj,?_⟩
  · exact (e.addOrderOf_eq Q).trans hQ
  · rw [hj]
    change ¬ p ∣ E.j.den → ‖(E.j : Padic p)‖ ≤ 1
    exact Padic.norm_rat_le_one


theorem Conjectures.CenterManuscripts.MazurFiveLift : (by
  classical
  exact letI : Fact (Nat.Prime 5) := ⟨by decide⟩; ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, ∃ (W : WeierstrassCurve (Padic 5)) (_ : W.IsElliptic) (_ : W.IsMinimal (PadicInt 5)) (R : W.toAffine.Point), addOrderOf R = addOrderOf P ∧ W.j = algebraMap ℚ (Padic 5) E.j ∧ (¬ 5 ∣ E.j.den → ‖W.j‖ ≤ 1)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact padicMinimalTransport 5

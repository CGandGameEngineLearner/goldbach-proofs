import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Final
import Conjectures.CenterManuscripts.SurfaceDigitLength.Main
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecFinal

theorem Conjectures.CenterManuscripts.SurfaceDigitLength : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ ∀ (e b : ℕ), 2 ≤ b → let d := fun z : ℤ => if z = 0 then 0 else Nat.log b z.natAbs + 1; let f := fun t x y z : ℤ => MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ),(b : ℤ),t]) ![x,y,z] G = 0; (W e ↔ ∃ x y z : ℤ, f (d z) x y z) ∧ (W e ↔ ∃ t x y z : ℤ, d z ≤ t.natAbs ∧ f t x y z) ∧ (W e → ∀ N : ℕ, ∃ x y z : ℤ, N ≤ d z ∧ f (d z) x y z)) :=
  SurfaceDigitLength.target_of_thm21 SurfaceCore.thm21 SurfaceDigitLength.sec3

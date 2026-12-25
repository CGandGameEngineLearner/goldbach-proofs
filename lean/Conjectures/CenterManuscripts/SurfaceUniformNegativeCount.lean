import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Finish

theorem Conjectures.CenterManuscripts.SurfaceUniformNegativeCount : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); (∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t)) ∧ ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H → let S := {p : ℕ × ℕ × (Fin 4 → ℂ) | ¬ W p.1 ∧ 2 ≤ p.2.1 ∧ Z p.1 p.2.1 p.2.2 ∧ ‖p.2.2 3‖ ≤ H ∧ ∃ A : Subring ℂ, ord A ∧ ∀ i, p.2.2 i ∈ A}; S.Finite ∧ (S.ncard:ℝ) ≤ C*(1+Real.log H)^2) := by
  exact Twig.result

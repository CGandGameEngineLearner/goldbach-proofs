import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Top

theorem Conjectures.CenterManuscripts.SurfaceImaginaryGrowth : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); let box := fun (A : Subring ℂ) (e b H : ℕ) => {v : Fin 4 → ℂ | Z e b v ∧ ∀ i, v i ∈ A ∧ ‖v i‖ ≤ H}; (∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t)) ∧ ∀ e : ℕ, W e → ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → ∃ c : ℝ, 0 < c ∧ (∀ H, (box A e b H).Finite) ∧ Filter.Tendsto (fun H : ℕ => ((box A e b H).ncard:ℝ)/(H:ℝ)^(2/(d:ℝ))) Filter.atTop (nhds c)) :=
  SIGTop.main

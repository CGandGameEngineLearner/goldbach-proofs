import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Interface

/-! Final shape (step S6 of PLAN.md): the verbatim body of the task statement after the choice of G,
from conjunct (1) for G and the structure facts `CountData` for every b and every order,
with the degree j depending only on e. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Polynomial

theorem final_shape (W : ℕ → Prop) (G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ))
    (hG : G.totalDegree = 3)
    (h1 : ∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, (∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧
      ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω)) →
      (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧
        MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0])
          ![v 1,v 2,v 3] G = 0 ∧
        ∃ t : ℕ, v 0 = t ∧ ((v 3=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖v 3‖ ∧ ‖v 3‖ < (b:ℝ)^t))))
    (h2 : ∀ e : ℕ, W e → ∃ j : ℕ, 0 < j ∧ ∀ b : ℕ, 2 ≤ b → ∀ ω : ℂ, ω.im ≠ 0 →
      IsIntegral ℤ ω → (∃ a c : ℤ, ω^2+a*ω+c=0) → CountData ω {v : Fin 4 → ℂ |
        MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0])
          ![v 1,v 2,v 3] G = 0} j) :
    G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); let box := fun (A : Subring ℂ) (e b H : ℕ) => {v : Fin 4 → ℂ | Z e b v ∧ ∀ i, v i ∈ A ∧ ‖v i‖ ≤ H}; (∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t)) ∧ ∀ e : ℕ, W e → ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → ∃ c : ℝ, 0 < c ∧ (∀ H, (box A e b H).Finite) ∧ Filter.Tendsto (fun H : ℕ => ((box A e b H).ncard:ℝ)/(H:ℝ)^(2/(d:ℝ))) Filter.atTop (nhds c) := by
  refine ⟨hG, ?_⟩
  intro ord Z len box
  refine ⟨h1, ?_⟩
  intro e he
  obtain ⟨j, hj, hc⟩ := h2 e he
  refine ⟨j, hj, fun b hb A hA => ?_⟩
  obtain ⟨ω, hω, hint, a, c, hq, hmem⟩ := hA
  exact count_of_data ω hω _ j hj (fun z => z ∈ A) hmem (hc b hb ω hω hint ⟨a, c, hq⟩)

end SurfaceImaginaryGrowth

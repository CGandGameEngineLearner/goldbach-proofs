import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Count
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Final
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Core2

/-! The assembled theorem (outside the namespace of the entry declaration). -/

namespace SIGTop

theorem main : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let ord := fun (A : Subring ℂ) => ∃ ω : ℂ, ω.im ≠ 0 ∧ IsIntegral ℤ ω ∧ ∃ a b : ℤ, ω^2+a*ω+b=0 ∧ ∀ z : ℂ, (z ∈ A ↔ ∃ x y : ℤ, z = x+y*ω); let Z := fun (e b : ℕ) (v : Fin 4 → ℂ) => MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ![(e:ℂ),(b:ℂ),v 0]) ![v 1,v 2,v 3] G = 0; let len := fun (b : ℕ) (z : ℂ) (t : ℕ) => (z=0 ∧ t=0) ∨ (0<t ∧ (b:ℝ)^(t-1) ≤ ‖z‖ ∧ ‖z‖ < (b:ℝ)^t); let box := fun (A : Subring ℂ) (e b H : ℕ) => {v : Fin 4 → ℂ | Z e b v ∧ ∀ i, v i ∈ A ∧ ‖v i‖ ≤ H}; (∀ e b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → (W e ↔ ∃ v : (Fin 4 → ℂ), (∀ i, v i ∈ A) ∧ Z e b v ∧ ∃ t : ℕ, v 0 = t ∧ len b (v 3) t)) ∧ ∀ e : ℕ, W e → ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∀ A : Subring ℂ, ord A → ∃ c : ℝ, 0 < c ∧ (∀ H, (box A e b H).Finite) ∧ Filter.Tendsto (fun H : ℕ => ((box A e b H).ncard:ℝ)/(H:ℝ)^(2/(d:ℝ))) Filter.atTop (nhds c)) := by
  intro W hW
  obtain ⟨D, X, L, hD, hc, hB⟩ := SIO.core_exists W hW.1
  obtain ⟨T0, C, r, C2, R0, htd, hT0, hcomp, hsound, hlift, hR01, hBC⟩ :=
    SurfaceImaginaryGrowth.coreD W D X L hD hc hB
  obtain ⟨htd', h1⟩ := SurfaceImaginaryGrowth.conj1_of W _ T0 C r C2 R0 htd hT0 hcomp hsound
  have hC1 : 1 ≤ SurfaceImaginaryGrowth.cC T0 C r C2 R0 := by
    unfold SurfaceImaginaryGrowth.cC; omega
  have hR0C : R0 ≤ (SurfaceImaginaryGrowth.cC T0 C r C2 R0 : ℝ) := by
    have h1 := Nat.le_ceil R0
    have h2 : ⌈R0⌉₊ ≤ SurfaceImaginaryGrowth.cC T0 C r C2 R0 := by
      unfold SurfaceImaginaryGrowth.cC; omega
    have h3 : ((⌈R0⌉₊ : ℕ) : ℝ) ≤ (SurfaceImaginaryGrowth.cC T0 C r C2 R0 : ℝ) := by
      exact_mod_cast h2
    linarith
  refine ⟨_, SurfaceImaginaryGrowth.final_shape W _ htd' h1 ?_⟩
  intro e he
  exact SurfaceImaginaryGrowth.count_main hD X L hc hlift hBC _ _ hC1 (by omega) hR0C e he

end SIGTop

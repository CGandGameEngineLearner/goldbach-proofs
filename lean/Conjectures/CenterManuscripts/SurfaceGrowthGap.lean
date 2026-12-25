import Mathlib
import Conjectures.CenterManuscripts.SurfaceGrowthGap.Assembly

theorem Conjectures.CenterManuscripts.SurfaceGrowthGap : (by
  classical
  exact ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) → ∀ ε : ℚ, 0 < ε → ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧ let N := fun (e b H : ℕ) => Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧ MvPolynomial.eval₂ (MvPolynomial.eval ![(e:ℤ),(b:ℤ),v 0]) ![v 1,v 2,v 3] G = 0}; (∃ C : ℝ, 0 < C ∧ ∀ b H : ℕ, 2 ≤ b → 2 ≤ H → ∀ E : Finset ℕ, (∀ e ∈ E, ¬ W e) → (∑ e ∈ E, (N e b H : ℝ)) ≤ C*(1+Real.log H)^(2+(ε:ℝ))) ∧ ∀ e : ℕ, W e → ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (fun H : ℕ => (N e b H : ℝ)/(H:ℝ)^(1/(d:ℝ))) Filter.atTop (nhds c)) :=
  SurfaceGrowthGap.main_theorem

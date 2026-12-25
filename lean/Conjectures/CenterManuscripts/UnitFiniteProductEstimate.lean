import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.ParameterConstruction

theorem Conjectures.CenterManuscripts.UnitFiniteProductEstimate : (by
  classical
  exact let U := fun (s d q : ℕ) (V B δ : ℝ) => let e := Real.exp 1; let A := (16*e*d)^(2*(s+1))*(s:ℝ)*Real.sqrt s*Real.log (2*(s:ℝ)*d)*Real.log (2*(d:ℝ)); let J := (2*(d:ℝ))^(2*s+1)*Real.log (2*(d:ℝ))*(Real.log (3*(d:ℝ)))^3; let M := 2*Real.exp (((s:ℝ)+1)*(6*s+5))*(d:ℝ)^(3*s)*Real.log (2*(d:ℝ))*(q:ℝ)^(s+1); let P := V/(d:ℝ)^(s-1); A*(d:ℝ)^s*(q:ℝ)/Real.log q * max (P*max 1 (Real.log (M*P/δ))) (δ*B/J); ∀ (K : Type) [Field K] [NumberField K] (v : NumberField.FinitePlace K) (s : ℕ), 2 ≤ s → ∀ (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) (z : K), (∀ i, u i ≠ 0) → (∀ t : Fin (s-1) → ℤ, (∏ i, (u i)^(t i)) = 1 → t = 0) → (∃ k : ℕ, 0 < k ∧ z^k = 1) → ∀ B : ℝ, 1 ≤ B → (∀ i, |(b i : ℝ)| ≤ B) → let y := z * ∏ i, (u i)^(b i); 1-y ≠ 0 → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → -Real.log (v (1-y)) ≤ U s (Module.finrank ℚ K) (Ideal.absNorm v.maximalIdeal.asIdeal) (∏ i, Height.logHeight₁ (u i)) B δ) := by
  intro U K _ _ v s hs u b z hu hi hz B hB hb y hy δ hδ hδ'
  apply le_of_not_gt
  intro hfail
  have hcounter : Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Counter v s :=
    ⟨u,b,z,B,δ,hs,hu,hi,hz,hB,hb,hy,hδ,hδ',hfail⟩
  exact Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Kummer.Frame.Path.no_counter hcounter

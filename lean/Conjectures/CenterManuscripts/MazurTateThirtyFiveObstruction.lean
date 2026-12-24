import Mathlib
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.D47
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.TateBridge
import Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction.M35Bridge


theorem Conjectures.CenterManuscripts.MazurTateThirtyFiveObstruction : (by
  classical
  exact ∀ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩; b ≠ 0 → W.Δ ≠ 0 → let step : ℚ × ℚ → ℚ × ℚ := fun p => let m := p.2 / p.1; let x := m^2 + (1-c)*m + b - p.1; (x,b-(m+1-c)*x); let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1; ¬ ((∀ i : ℕ, i ≤ 15 → X i ≠ 0) ∧ X 15 = X (15+1))) := by
  intro b c W hb hΔ step X he
  obtain ⟨u,v,hu,hv,h⟩ := X35.parameters b c hb hΔ he
  obtain ⟨x,y,hx,hxy⟩ := X35.bridge hu hv h
  exact hx (MazurTorsion.OrderThirtyFive.xZeroThirtyFive_affine_abscissa_eq_zero
    (x := x) (y := y) hxy)

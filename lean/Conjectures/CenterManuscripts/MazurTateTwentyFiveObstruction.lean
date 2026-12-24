import Mathlib
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.TateFactors
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.ChooseForm
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.NormEnd
import Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction.CyclicHeight


theorem Conjectures.CenterManuscripts.MazurTateTwentyFiveObstruction : (by
  classical
  exact ∀ b c : ℚ, let W : WeierstrassCurve ℚ := ⟨1-c,-b,-b,0,0⟩; b ≠ 0 → W.Δ ≠ 0 → let step : ℚ × ℚ → ℚ × ℚ := fun p => let m := p.2 / p.1; let x := m^2 + (1-c)*m + b - p.1; (x,b-(m+1-c)*x); let X : ℕ → ℚ := fun i => ((step^[i]) (b,b*c)).1; ¬ ((∀ i : ℕ, i ≤ 10 → X i ≠ 0) ∧ X 10 = X (10+1))) := by
  intro b c W hb hΔ step X he
  obtain ⟨a,d,ha,hd,hc,hv⟩ := M25.factors b c hb hΔ he
  obtain ⟨x,y,hxy,hc',hx,hy,hv'⟩ := M25.choose_form ha hd hc hv
  exact M25.Cyclo.norm_end hxy hc' hx hy hv' (M25.quintic_height hxy hc' hv')

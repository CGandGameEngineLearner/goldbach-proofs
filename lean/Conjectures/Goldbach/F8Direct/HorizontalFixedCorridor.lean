import Conjectures.Goldbach.F8Direct.HorizontalTaylor
import Conjectures.Goldbach.F8Direct.CorridorGrid
import Conjectures.Goldbach.F8Direct.FixedCorridorBudget

namespace F8Direct.HorizontalFixedCorridor
open Set
noncomputable section

def MidpointCertificates : Prop := ∀ j : Fin 32,
  (FixedCorridorBudget.lower j:ℝ)/(FixedCorridorBudget.scale:ℝ) ≤
    (HorizontalTaylor.approx (CorridorGrid.midpoint j)).re ∧
  |(HorizontalTaylor.first (CorridorGrid.midpoint j)).re| ≤
    (FixedCorridorBudget.slope j:ℝ)/(FixedCorridorBudget.scale:ℝ)

theorem top_lower (hcert : MidpointCertificates) {σ : ℝ}
    (hσ : σ ∈ Icc (1/2:ℝ) (5/4:ℝ)) :
    (3/40:ℝ) < (Zero1.chi.LFunction ((σ:ℂ)+1000*Complex.I)).re := by
  obtain ⟨j,hj⟩ := CorridorGrid.cover hσ
  exact (FixedCorridorBudget.real_budget j).trans_le
    (HorizontalTaylor.real_cell_lower hσ (CorridorGrid.midpoint_mem j) hj
      (hcert j).1 (hcert j).2)

theorem top_positive (hcert : MidpointCertificates) :
    ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+1000*Complex.I)).re := by
  intro σ hσ
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 5/4)] at hσ
  exact (by norm_num : (0:ℝ) < 3/40).trans (top_lower hcert hσ)

end
end F8Direct.HorizontalFixedCorridor

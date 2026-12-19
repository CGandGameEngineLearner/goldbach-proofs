module

public import EHP.Certificates.Generated.ConditionalDescent.Step12Order7
public import EHP.Certificates.Generated.ConditionalDescent.Step12Order6
public import EHP.Certificates.Generated.ConditionalDescent.Step12Order5
public import EHP.Certificates.Generated.ConditionalDescent.Step12Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step12Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step12Order2

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def steps12 : List ConditionalDescentStep := [step12_7, step12_6, step12_5, step12_4, step12_3, step12_2]

theorem checked12 : row12.valid 12 ∧ conditionalDescentCovers (43/50) row12 12 #[] steps12=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps12, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked12_7, checked12_6, checked12_5, checked12_4, checked12_3, checked12_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

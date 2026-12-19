module

public import EHP.Certificates.Generated.ConditionalDescent.Step10Order5
public import EHP.Certificates.Generated.ConditionalDescent.Step10Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step10Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step10Order2

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def steps10 : List ConditionalDescentStep := [step10_5, step10_4, step10_3, step10_2]

theorem checked10 : row10.valid 10 ∧ conditionalDescentCovers (841/1000) row10 10 #[] steps10=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps10, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked10_5, checked10_4, checked10_3, checked10_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

module

public import EHP.Certificates.Generated.ConditionalDescent.Step13Order8
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order7
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order6
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order5
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step13Order2

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def steps13 : List ConditionalDescentStep := [step13_8, step13_7, step13_6, step13_5, step13_4, step13_3, step13_2]

theorem checked13 : row13.valid 13 ∧ conditionalDescentCovers (827/1000) row13 13 #[] steps13=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps13, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked13_8, checked13_7, checked13_6, checked13_5, checked13_4, checked13_3, checked13_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

module

public import EHP.Certificates.Generated.ConditionalDescent.Step11Order6
public import EHP.Certificates.Generated.ConditionalDescent.Step11Order5
public import EHP.Certificates.Generated.ConditionalDescent.Step11Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step11Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step11Order2

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def steps11 : List ConditionalDescentStep := [step11_6, step11_5, step11_4, step11_3, step11_2]

theorem checked11 : row11.valid 11 ∧ conditionalDescentCovers (431/500) row11 11 #[] steps11=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps11, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked11_6, checked11_5, checked11_4, checked11_3, checked11_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

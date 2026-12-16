module

public import EHP.Certificates.Generated.ConditionalDescent.Step14Order9
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order8
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order7
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order6
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order5
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order4
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order3
public import EHP.Certificates.Generated.ConditionalDescent.Step14Order2

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

def steps14 : List ConditionalDescentStep := [step14_9, step14_8, step14_7, step14_6, step14_5, step14_4, step14_3, step14_2]

theorem checked14 : row14.valid 14 ∧ conditionalDescentCovers (33/40) row14 14 #[] steps14=true := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [steps14, conditionalDescentCovers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨checked14_9, checked14_8, checked14_7, checked14_6, checked14_5, checked14_4, checked14_3, checked14_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

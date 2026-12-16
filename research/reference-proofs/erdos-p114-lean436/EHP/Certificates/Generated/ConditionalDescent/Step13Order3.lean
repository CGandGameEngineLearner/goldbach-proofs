module

public import EHP.Certificates.Generated.ConditionalDescent.Data13

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell13_3_0 : (band13_3_0).valid 13 10 bounds13_4 bounds13_3 (827/1000) (197371478102009/100000000000000) (523596541/500000000) (0) := by
  decide +kernel

private theorem cell13_3_1 : (band13_3_1).valid 13 10 bounds13_4 bounds13_3 (827/1000) (197371478102009/100000000000000) (523596541/500000000) (83/128) := by
  decide +kernel

theorem checked13_3 : (step13_3).valid 13 bounds13_4 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_3_0, cell13_3_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

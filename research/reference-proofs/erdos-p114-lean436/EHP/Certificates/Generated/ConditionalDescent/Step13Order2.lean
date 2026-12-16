module

public import EHP.Certificates.Generated.ConditionalDescent.Data13

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell13_2_0 : (band13_2_0).valid 13 11 bounds13_3 bounds13_2 (827/1000) (51867037741667/10000000000000) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell13_2_1 : (band13_2_1).valid 13 11 bounds13_3 bounds13_2 (827/1000) (51867037741667/10000000000000) (138832971/125000000) (21/64) := by
  decide +kernel

theorem checked13_2 : (step13_2).valid 13 bounds13_3 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_2_0, cell13_2_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

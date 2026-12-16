module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_3_0 : (band14_3_0).valid 14 11 bounds14_4 bounds14_3 (33/40) (53877913640793/25000000000000) (523596541/500000000) (0) := by
  decide +kernel

private theorem cell14_3_1 : (band14_3_1).valid 14 11 bounds14_4 bounds14_3 (33/40) (53877913640793/25000000000000) (523596541/500000000) (5/8) := by
  decide +kernel

theorem checked14_3 : (step14_3).valid 14 bounds14_4 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_3_0, cell14_3_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

module

public import EHP.Certificates.Generated.ConditionalDescent.Data11

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell11_3_0 : (band11_3_0).valid 11 8 bounds11_4 bounds11_3 (431/500) (58115474048289/50000000000000) (523596541/500000000) (0) := by
  decide +kernel

private theorem cell11_3_1 : (band11_3_1).valid 11 8 bounds11_4 bounds11_3 (431/500) (58115474048289/50000000000000) (523596541/500000000) (55/64) := by
  decide +kernel

theorem checked11_3 : (step11_3).valid 11 bounds11_4 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_3_0, cell11_3_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

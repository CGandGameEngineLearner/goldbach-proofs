module

public import EHP.Certificates.Generated.ConditionalDescent.Data11

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell11_2_0 : (band11_2_0).valid 11 9 bounds11_3 bounds11_2 (431/500) (38937855923059/12500000000000) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell11_2_1 : (band11_2_1).valid 11 9 bounds11_3 bounds11_2 (431/500) (38937855923059/12500000000000) (138832971/125000000) (1/2) := by
  decide +kernel

theorem checked11_2 : (step11_2).valid 11 bounds11_3 (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_2_0, cell11_2_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

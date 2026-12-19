module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_2_0 : (band14_2_0).valid 14 12 bounds14_3 bounds14_2 (33/40) (280951195824479/50000000000000) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell14_2_1 : (band14_2_1).valid 14 12 bounds14_3 bounds14_2 (33/40) (280951195824479/50000000000000) (138832971/125000000) (5/16) := by
  decide +kernel

theorem checked14_2 : (step14_2).valid 14 bounds14_3 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_2_0, cell14_2_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

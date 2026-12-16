module

public import EHP.Certificates.Generated.ConditionalDescent.Data10

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell10_2_0 : (band10_2_0).valid 10 8 bounds10_3 bounds10_2 (841/1000) (617/250) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell10_2_1 : (band10_2_1).valid 10 8 bounds10_3 bounds10_2 (841/1000) (617/250) (138832971/125000000) (19/32) := by
  decide +kernel

theorem checked10_2 : (step10_2).valid 10 bounds10_3 (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_2_0, cell10_2_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

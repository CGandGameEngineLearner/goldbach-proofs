module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_4_0 : (band14_4_0).valid 14 10 bounds14_5 bounds14_4 (33/40) (53997235410193/50000000000000) (1026171387/1000000000) (0) := by
  decide +kernel

private theorem cell14_4_1 : (band14_4_1).valid 14 10 bounds14_5 bounds14_4 (33/40) (53997235410193/50000000000000) (1026171387/1000000000) (7/8) := by
  decide +kernel

theorem checked14_4 : (step14_4).valid 14 bounds14_5 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_4_0, cell14_4_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

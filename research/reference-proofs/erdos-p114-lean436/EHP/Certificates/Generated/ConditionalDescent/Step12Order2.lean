module

public import EHP.Certificates.Generated.ConditionalDescent.Data12

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell12_2_0 : (band12_2_0).valid 12 10 bounds12_3 bounds12_2 (43/50) (77905672144937/20000000000000) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell12_2_1 : (band12_2_1).valid 12 10 bounds12_3 bounds12_2 (43/50) (77905672144937/20000000000000) (138832971/125000000) (27/64) := by
  decide +kernel

theorem checked12_2 : (step12_2).valid 12 bounds12_3 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_2_0, cell12_2_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

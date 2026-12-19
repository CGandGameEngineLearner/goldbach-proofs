module

public import EHP.Certificates.Generated.ConditionalDescent.Data12

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell12_3_0 : (band12_3_0).valid 12 9 bounds12_4 bounds12_3 (43/50) (147336590181147/100000000000000) (523596541/500000000) (0) := by
  decide +kernel

private theorem cell12_3_1 : (band12_3_1).valid 12 9 bounds12_4 bounds12_3 (43/50) (147336590181147/100000000000000) (523596541/500000000) (49/64) := by
  decide +kernel

theorem checked12_3 : (step12_3).valid 12 bounds12_4 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_3_0, cell12_3_1, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

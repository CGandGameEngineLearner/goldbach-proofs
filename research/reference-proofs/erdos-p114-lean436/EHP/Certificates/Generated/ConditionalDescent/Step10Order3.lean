module

public import EHP.Certificates.Generated.ConditionalDescent.Data10

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell10_3_0 : (band10_3_0).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (0) := by
  decide +kernel

private theorem cell10_3_1 : (band10_3_1).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (117/128) := by
  decide +kernel

private theorem cell10_3_2 : (band10_3_2).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (59/64) := by
  decide +kernel

private theorem cell10_3_3 : (band10_3_3).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (119/128) := by
  decide +kernel

private theorem cell10_3_4 : (band10_3_4).valid 10 7 bounds10_4 bounds10_3 (841/1000) (237/250) (523596541/500000000) (121/128) := by
  decide +kernel

theorem checked10_3 : (step10_3).valid 10 bounds10_4 (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_3, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_3_0, cell10_3_1, cell10_3_2, cell10_3_3, cell10_3_4, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

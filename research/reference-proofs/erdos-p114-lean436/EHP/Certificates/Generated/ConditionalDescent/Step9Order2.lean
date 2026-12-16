module

public import EHP.Certificates.Generated.ConditionalDescent.Data9

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell9_2_0 : (band9_2_0).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell9_2_1 : (band9_2_1).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (165/256) := by
  decide +kernel

private theorem cell9_2_2 : (band9_2_2).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (21/32) := by
  decide +kernel

private theorem cell9_2_3 : (band9_2_3).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (169/256) := by
  decide +kernel

private theorem cell9_2_4 : (band9_2_4).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (85/128) := by
  decide +kernel

private theorem cell9_2_5 : (band9_2_5).valid 9 7 bounds9_3 bounds9_2 (41/50) (54813/25000) (138832971/125000000) (179/256) := by
  decide +kernel

theorem checked9_2 : (step9_2).valid 9 bounds9_3 (41/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step9_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell9_2_0, cell9_2_1, cell9_2_2, cell9_2_3, cell9_2_4, cell9_2_5, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

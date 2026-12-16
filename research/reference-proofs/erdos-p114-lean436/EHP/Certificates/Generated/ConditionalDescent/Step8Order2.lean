module

public import EHP.Certificates.Generated.ConditionalDescent.Data8

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell8_2_0 : (band8_2_0).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (0) := by
  decide +kernel

private theorem cell8_2_1 : (band8_2_1).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1439/2048) := by
  decide +kernel

private theorem cell8_2_2 : (band8_2_2).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (23/32) := by
  decide +kernel

private theorem cell8_2_3 : (band8_2_3).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (739/1024) := by
  decide +kernel

private theorem cell8_2_4 : (band8_2_4).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1479/2048) := by
  decide +kernel

private theorem cell8_2_5 : (band8_2_5).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (743/1024) := by
  decide +kernel

private theorem cell8_2_6 : (band8_2_6).valid 8 6 bounds8_3 bounds8_2 (39/50) (23947/12500) (138832971/125000000) (1545/2048) := by
  decide +kernel

theorem checked8_2 : (step8_2).valid 8 bounds8_3 (39/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step8_2, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell8_2_0, cell8_2_1, cell8_2_2, cell8_2_3, cell8_2_4, cell8_2_5, cell8_2_6, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

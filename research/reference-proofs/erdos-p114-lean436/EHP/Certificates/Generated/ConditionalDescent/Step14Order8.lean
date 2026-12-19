module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_8_0 : (band14_8_0).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (0) := by
  decide +kernel

private theorem cell14_8_1 : (band14_8_1).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (5/8) := by
  decide +kernel

private theorem cell14_8_2 : (band14_8_2).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (11/16) := by
  decide +kernel

private theorem cell14_8_3 : (band14_8_3).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (3/4) := by
  decide +kernel

private theorem cell14_8_4 : (band14_8_4).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (13/16) := by
  decide +kernel

private theorem cell14_8_5 : (band14_8_5).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (7/8) := by
  decide +kernel

private theorem cell14_8_6 : (band14_8_6).valid 14 6 bounds14_9 bounds14_8 (33/40) (15892144209013/100000000000000) (1006454531/1000000000) (15/16) := by
  decide +kernel

theorem checked14_8 : (step14_8).valid 14 bounds14_9 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_8, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_8_0, cell14_8_1, cell14_8_2, cell14_8_3, cell14_8_4, cell14_8_5, cell14_8_6, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

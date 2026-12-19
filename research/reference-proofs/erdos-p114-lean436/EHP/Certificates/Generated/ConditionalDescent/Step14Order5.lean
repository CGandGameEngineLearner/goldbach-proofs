module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_5_0 : (band14_5_0).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (0) := by
  decide +kernel

private theorem cell14_5_1 : (band14_5_1).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (9/16) := by
  decide +kernel

private theorem cell14_5_2 : (band14_5_2).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (5/8) := by
  decide +kernel

private theorem cell14_5_3 : (band14_5_3).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (11/16) := by
  decide +kernel

private theorem cell14_5_4 : (band14_5_4).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (3/4) := by
  decide +kernel

private theorem cell14_5_5 : (band14_5_5).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (13/16) := by
  decide +kernel

private theorem cell14_5_6 : (band14_5_6).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (7/8) := by
  decide +kernel

private theorem cell14_5_7 : (band14_5_7).valid 14 9 bounds14_6 bounds14_5 (33/40) (12326614138003/20000000000000) (50832027/50000000) (15/16) := by
  decide +kernel

theorem checked14_5 : (step14_5).valid 14 bounds14_6 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_5_0, cell14_5_1, cell14_5_2, cell14_5_3, cell14_5_4, cell14_5_5, cell14_5_6, cell14_5_7, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_9_0 : (band14_9_0).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (0) := by
  decide +kernel

private theorem cell14_9_1 : (band14_9_1).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (7/8) := by
  decide +kernel

private theorem cell14_9_2 : (band14_9_2).valid 14 5 #[] bounds14_9 (33/40) (10450124619293/100000000000000) (251273763/250000000) (15/16) := by
  decide +kernel

theorem checked14_9 : (step14_9).valid 14 #[] (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_9, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_9_0, cell14_9_1, cell14_9_2, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

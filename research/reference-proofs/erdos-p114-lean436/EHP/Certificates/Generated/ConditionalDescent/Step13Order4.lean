module

public import EHP.Certificates.Generated.ConditionalDescent.Data13

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell13_4_0 : (band13_4_0).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (0) := by
  decide +kernel

private theorem cell13_4_1 : (band13_4_1).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (7/8) := by
  decide +kernel

private theorem cell13_4_2 : (band13_4_2).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (113/128) := by
  decide +kernel

private theorem cell13_4_3 : (band13_4_3).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (57/64) := by
  decide +kernel

private theorem cell13_4_4 : (band13_4_4).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (115/128) := by
  decide +kernel

private theorem cell13_4_5 : (band13_4_5).valid 13 9 bounds13_5 bounds13_4 (827/1000) (97929993639681/100000000000000) (1026171387/1000000000) (59/64) := by
  decide +kernel

theorem checked13_4 : (step13_4).valid 13 bounds13_5 (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_4, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_4_0, cell13_4_1, cell13_4_2, cell13_4_3, cell13_4_4, cell13_4_5, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

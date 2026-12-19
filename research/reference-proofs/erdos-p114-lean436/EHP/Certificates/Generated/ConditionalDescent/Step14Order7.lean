module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_7_0 : (band14_7_0).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (0) := by
  decide +kernel

private theorem cell14_7_1 : (band14_7_1).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (5/8) := by
  decide +kernel

private theorem cell14_7_2 : (band14_7_2).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (11/16) := by
  decide +kernel

private theorem cell14_7_3 : (band14_7_3).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (3/4) := by
  decide +kernel

private theorem cell14_7_4 : (band14_7_4).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (13/16) := by
  decide +kernel

private theorem cell14_7_5 : (band14_7_5).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (7/8) := by
  decide +kernel

private theorem cell14_7_6 : (band14_7_6).valid 14 7 bounds14_8 bounds14_7 (33/40) (12131744222157/50000000000000) (1008442061/1000000000) (15/16) := by
  decide +kernel

theorem checked14_7 : (step14_7).valid 14 bounds14_8 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_7_0, cell14_7_1, cell14_7_2, cell14_7_3, cell14_7_4, cell14_7_5, cell14_7_6, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

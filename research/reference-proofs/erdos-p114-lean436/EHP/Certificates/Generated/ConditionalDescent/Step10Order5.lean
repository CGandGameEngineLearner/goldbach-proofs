module

public import EHP.Certificates.Generated.ConditionalDescent.Data10

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell10_5_0 : (band10_5_0).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (0) := by
  decide +kernel

private theorem cell10_5_1 : (band10_5_1).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (97/128) := by
  decide +kernel

private theorem cell10_5_2 : (band10_5_2).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (49/64) := by
  decide +kernel

private theorem cell10_5_3 : (band10_5_3).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (99/128) := by
  decide +kernel

private theorem cell10_5_4 : (band10_5_4).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (25/32) := by
  decide +kernel

private theorem cell10_5_5 : (band10_5_5).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (101/128) := by
  decide +kernel

private theorem cell10_5_6 : (band10_5_6).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (51/64) := by
  decide +kernel

private theorem cell10_5_7 : (band10_5_7).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (103/128) := by
  decide +kernel

private theorem cell10_5_8 : (band10_5_8).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (13/16) := by
  decide +kernel

private theorem cell10_5_9 : (band10_5_9).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (105/128) := by
  decide +kernel

private theorem cell10_5_10 : (band10_5_10).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (107/128) := by
  decide +kernel

private theorem cell10_5_11 : (band10_5_11).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (27/32) := by
  decide +kernel

private theorem cell10_5_12 : (band10_5_12).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (109/128) := by
  decide +kernel

private theorem cell10_5_13 : (band10_5_13).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (111/128) := by
  decide +kernel

private theorem cell10_5_14 : (band10_5_14).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (115/128) := by
  decide +kernel

private theorem cell10_5_15 : (band10_5_15).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (15/16) := by
  decide +kernel

private theorem cell10_5_16 : (band10_5_16).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (31/32) := by
  decide +kernel

private theorem cell10_5_17 : (band10_5_17).valid 10 5 #[] bounds10_5 (841/1000) (63/250) (50832027/50000000) (127/128) := by
  decide +kernel

theorem checked10_5 : (step10_5).valid 10 #[] (841/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step10_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell10_5_0, cell10_5_1, cell10_5_2, cell10_5_3, cell10_5_4, cell10_5_5, cell10_5_6, cell10_5_7, cell10_5_8, cell10_5_9, cell10_5_10, cell10_5_11, cell10_5_12, cell10_5_13, cell10_5_14, cell10_5_15, cell10_5_16, cell10_5_17, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

module

public import EHP.Certificates.Generated.ConditionalDescent.Data12

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell12_5_0 : (band12_5_0).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (0) := by
  decide +kernel

private theorem cell12_5_1 : (band12_5_1).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (35/64) := by
  decide +kernel

private theorem cell12_5_2 : (band12_5_2).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (9/16) := by
  decide +kernel

private theorem cell12_5_3 : (band12_5_3).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (37/64) := by
  decide +kernel

private theorem cell12_5_4 : (band12_5_4).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (19/32) := by
  decide +kernel

private theorem cell12_5_5 : (band12_5_5).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (39/64) := by
  decide +kernel

private theorem cell12_5_6 : (band12_5_6).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (5/8) := by
  decide +kernel

private theorem cell12_5_7 : (band12_5_7).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (21/32) := by
  decide +kernel

private theorem cell12_5_8 : (band12_5_8).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (11/16) := by
  decide +kernel

private theorem cell12_5_9 : (band12_5_9).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (47/64) := by
  decide +kernel

private theorem cell12_5_10 : (band12_5_10).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (3/4) := by
  decide +kernel

private theorem cell12_5_11 : (band12_5_11).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (49/64) := by
  decide +kernel

private theorem cell12_5_12 : (band12_5_12).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (51/64) := by
  decide +kernel

private theorem cell12_5_13 : (band12_5_13).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (27/32) := by
  decide +kernel

private theorem cell12_5_14 : (band12_5_14).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (57/64) := by
  decide +kernel

private theorem cell12_5_15 : (band12_5_15).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (59/64) := by
  decide +kernel

private theorem cell12_5_16 : (band12_5_16).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (15/16) := by
  decide +kernel

private theorem cell12_5_17 : (band12_5_17).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (61/64) := by
  decide +kernel

private theorem cell12_5_18 : (band12_5_18).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (31/32) := by
  decide +kernel

private theorem cell12_5_19 : (band12_5_19).valid 12 7 bounds12_6 bounds12_5 (43/50) (2547306245041/6250000000000) (50832027/50000000) (63/64) := by
  decide +kernel

theorem checked12_5 : (step12_5).valid 12 bounds12_6 (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_5, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_5_0, cell12_5_1, cell12_5_2, cell12_5_3, cell12_5_4, cell12_5_5, cell12_5_6, cell12_5_7, cell12_5_8, cell12_5_9, cell12_5_10, cell12_5_11, cell12_5_12, cell12_5_13, cell12_5_14, cell12_5_15, cell12_5_16, cell12_5_17, cell12_5_18, cell12_5_19, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

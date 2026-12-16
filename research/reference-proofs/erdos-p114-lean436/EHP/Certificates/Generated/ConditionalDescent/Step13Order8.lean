module

public import EHP.Certificates.Generated.ConditionalDescent.Data13

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell13_8_0 : (band13_8_0).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (0) := by
  decide +kernel

private theorem cell13_8_1 : (band13_8_1).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (93/128) := by
  decide +kernel

private theorem cell13_8_2 : (band13_8_2).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (47/64) := by
  decide +kernel

private theorem cell13_8_3 : (band13_8_3).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (95/128) := by
  decide +kernel

private theorem cell13_8_4 : (band13_8_4).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (3/4) := by
  decide +kernel

private theorem cell13_8_5 : (band13_8_5).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (97/128) := by
  decide +kernel

private theorem cell13_8_6 : (band13_8_6).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (49/64) := by
  decide +kernel

private theorem cell13_8_7 : (band13_8_7).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (99/128) := by
  decide +kernel

private theorem cell13_8_8 : (band13_8_8).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (25/32) := by
  decide +kernel

private theorem cell13_8_9 : (band13_8_9).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (101/128) := by
  decide +kernel

private theorem cell13_8_10 : (band13_8_10).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (51/64) := by
  decide +kernel

private theorem cell13_8_11 : (band13_8_11).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (103/128) := by
  decide +kernel

private theorem cell13_8_12 : (band13_8_12).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (13/16) := by
  decide +kernel

private theorem cell13_8_13 : (band13_8_13).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (53/64) := by
  decide +kernel

private theorem cell13_8_14 : (band13_8_14).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (27/32) := by
  decide +kernel

private theorem cell13_8_15 : (band13_8_15).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (109/128) := by
  decide +kernel

private theorem cell13_8_16 : (band13_8_16).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (7/8) := by
  decide +kernel

private theorem cell13_8_17 : (band13_8_17).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (59/64) := by
  decide +kernel

private theorem cell13_8_18 : (band13_8_18).valid 13 5 #[] bounds13_8 (827/1000) (2669106557379/20000000000000) (1006454531/1000000000) (31/32) := by
  decide +kernel

theorem checked13_8 : (step13_8).valid 13 #[] (827/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step13_8, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell13_8_0, cell13_8_1, cell13_8_2, cell13_8_3, cell13_8_4, cell13_8_5, cell13_8_6, cell13_8_7, cell13_8_8, cell13_8_9, cell13_8_10, cell13_8_11, cell13_8_12, cell13_8_13, cell13_8_14, cell13_8_15, cell13_8_16, cell13_8_17, cell13_8_18, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

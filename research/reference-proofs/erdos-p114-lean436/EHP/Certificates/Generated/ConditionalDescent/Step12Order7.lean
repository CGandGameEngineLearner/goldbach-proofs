module

public import EHP.Certificates.Generated.ConditionalDescent.Data12

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell12_7_0 : (band12_7_0).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (0) := by
  decide +kernel

private theorem cell12_7_1 : (band12_7_1).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (25/32) := by
  decide +kernel

private theorem cell12_7_2 : (band12_7_2).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (51/64) := by
  decide +kernel

private theorem cell12_7_3 : (band12_7_3).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (13/16) := by
  decide +kernel

private theorem cell12_7_4 : (band12_7_4).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (53/64) := by
  decide +kernel

private theorem cell12_7_5 : (band12_7_5).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (55/64) := by
  decide +kernel

private theorem cell12_7_6 : (band12_7_6).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (57/64) := by
  decide +kernel

private theorem cell12_7_7 : (band12_7_7).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (15/16) := by
  decide +kernel

private theorem cell12_7_8 : (band12_7_8).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (31/32) := by
  decide +kernel

private theorem cell12_7_9 : (band12_7_9).valid 12 5 #[] bounds12_7 (43/50) (15250895800219/100000000000000) (1008442061/1000000000) (63/64) := by
  decide +kernel

theorem checked12_7 : (step12_7).valid 12 #[] (43/50) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step12_7, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell12_7_0, cell12_7_1, cell12_7_2, cell12_7_3, cell12_7_4, cell12_7_5, cell12_7_6, cell12_7_7, cell12_7_8, cell12_7_9, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

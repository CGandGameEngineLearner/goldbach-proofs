module

public import EHP.Certificates.Generated.ConditionalDescent.Data11

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell11_6_0 : (band11_6_0).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (0) := by
  decide +kernel

private theorem cell11_6_1 : (band11_6_1).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (25/32) := by
  decide +kernel

private theorem cell11_6_2 : (band11_6_2).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (51/64) := by
  decide +kernel

private theorem cell11_6_3 : (band11_6_3).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (13/16) := by
  decide +kernel

private theorem cell11_6_4 : (band11_6_4).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (53/64) := by
  decide +kernel

private theorem cell11_6_5 : (band11_6_5).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (55/64) := by
  decide +kernel

private theorem cell11_6_6 : (band11_6_6).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (57/64) := by
  decide +kernel

private theorem cell11_6_7 : (band11_6_7).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (15/16) := by
  decide +kernel

private theorem cell11_6_8 : (band11_6_8).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (31/32) := by
  decide +kernel

private theorem cell11_6_9 : (band11_6_9).valid 11 5 #[] bounds11_6 (431/500) (9072048919701/50000000000000) (505757547/500000000) (63/64) := by
  decide +kernel

theorem checked11_6 : (step11_6).valid 11 #[] (431/500) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step11_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell11_6_0, cell11_6_1, cell11_6_2, cell11_6_3, cell11_6_4, cell11_6_5, cell11_6_6, cell11_6_7, cell11_6_8, cell11_6_9, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

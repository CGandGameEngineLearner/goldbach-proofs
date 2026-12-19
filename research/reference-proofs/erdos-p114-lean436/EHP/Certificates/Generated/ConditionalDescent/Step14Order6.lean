module

public import EHP.Certificates.Generated.ConditionalDescent.Data14

@[expose] public section
namespace EHP.Certificates.ConditionalDescent

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

private theorem cell14_6_0 : (band14_6_0).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (0) := by
  decide +kernel

private theorem cell14_6_1 : (band14_6_1).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (5/8) := by
  decide +kernel

private theorem cell14_6_2 : (band14_6_2).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (11/16) := by
  decide +kernel

private theorem cell14_6_3 : (band14_6_3).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (3/4) := by
  decide +kernel

private theorem cell14_6_4 : (band14_6_4).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (13/16) := by
  decide +kernel

private theorem cell14_6_5 : (band14_6_5).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (7/8) := by
  decide +kernel

private theorem cell14_6_6 : (band14_6_6).valid 14 8 bounds14_7 bounds14_6 (33/40) (757123554941/2000000000000) (505757547/500000000) (15/16) := by
  decide +kernel

theorem checked14_6 : (step14_6).valid 14 bounds14_7 (33/40) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp only [step14_6, descentRadiusCover, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨cell14_6_0, cell14_6_1, cell14_6_2, cell14_6_3, cell14_6_4, cell14_6_5, cell14_6_6, by decide +kernel⟩

end EHP.Certificates.ConditionalDescent

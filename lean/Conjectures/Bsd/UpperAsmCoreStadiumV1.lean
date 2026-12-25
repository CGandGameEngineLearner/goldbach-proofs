import Mathlib
import Conjectures.Bsd.ClosureUpperAssemblyCoreV1

theorem Conjectures.Bsd.UpperAsmCoreStadiumV1 : (Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreStadiumProp) := by
  unfold Conjectures.Bsd.UpperAssemblyCoreV1.AsmCoreStadiumProp
  intro α Slow J Flight Choreo wingK overhead prem gateVal rampVal jitterVal hprem hover hF hC hstep
  filter_upwards [hF, hC] with a hFa hCa
  obtain ⟨k, K, hK, hq⟩ := hstep a hFa hCa
  refine ⟨max 1 k, le_max_left _ _, ?_⟩
  have hk : k ≤ max (max 1 k) wingK := le_trans (le_max_right 1 k) (le_max_left _ _)
  have hmul : k * prem ≤ max (max 1 k) wingK * prem := mul_le_mul_of_nonneg_right hk hprem
  exact ⟨fun j => le_trans (hq.gate j) hmul, fun j => le_trans (hq.ramp j) hmul,
    fun j => le_trans (hq.jitter j) hmul⟩

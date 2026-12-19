module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Cells
public import EHP.Certificates.Generated.PairedFirstDerivative.Degree007.Phase20To23

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem areaChecked7 : ∀ f : Fin 24, ∀ k : Fin 84, 10128 ≤ (grid7).area 7 1 (table7).heights f.val k.val := by
  rintro ⟨f,hf⟩ k
  rw [← PairedStripGrid.areaSum_eq]
  interval_cases f
  · exact phase7_0 k
  · exact phase7_1 k
  · exact phase7_2 k
  · exact phase7_3 k
  · exact phase7_4 k
  · exact phase7_5 k
  · exact phase7_6 k
  · exact phase7_7 k
  · exact phase7_8 k
  · exact phase7_9 k
  · exact phase7_10 k
  · exact phase7_11 k
  · exact phase7_12 k
  · exact phase7_13 k
  · exact phase7_14 k
  · exact phase7_15 k
  · exact phase7_16 k
  · exact phase7_17 k
  · exact phase7_18 k
  · exact phase7_19 k
  · exact phase7_20 k
  · exact phase7_21 k
  · exact phase7_22 k
  · exact phase7_23 k

end EHP.Certificates.PairedFirstDerivative

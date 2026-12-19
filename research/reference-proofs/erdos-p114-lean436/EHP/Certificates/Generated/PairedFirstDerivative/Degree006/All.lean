module

public import EHP.Certificates.Generated.PairedFirstDerivative.Degree006.Cells
public import EHP.Certificates.Generated.PairedFirstDerivative.Degree006.Phase20To23

@[expose] public section
namespace EHP.Certificates.PairedFirstDerivative

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem areaChecked6 : ∀ f : Fin 24, ∀ k : Fin 72, 8836 ≤ (grid6).area 6 1 (table6).heights f.val k.val := by
  rintro ⟨f,hf⟩ k
  rw [← PairedStripGrid.areaSum_eq]
  interval_cases f
  · exact phase6_0 k
  · exact phase6_1 k
  · exact phase6_2 k
  · exact phase6_3 k
  · exact phase6_4 k
  · exact phase6_5 k
  · exact phase6_6 k
  · exact phase6_7 k
  · exact phase6_8 k
  · exact phase6_9 k
  · exact phase6_10 k
  · exact phase6_11 k
  · exact phase6_12 k
  · exact phase6_13 k
  · exact phase6_14 k
  · exact phase6_15 k
  · exact phase6_16 k
  · exact phase6_17 k
  · exact phase6_18 k
  · exact phase6_19 k
  · exact phase6_20 k
  · exact phase6_21 k
  · exact phase6_22 k
  · exact phase6_23 k

end EHP.Certificates.PairedFirstDerivative

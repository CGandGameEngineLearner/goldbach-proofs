module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P089

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 89) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14846782) 24) (Dyadic.ofIntWithPrec (-14474576) 24)), (.Icc (Dyadic.ofIntWithPrec (-8316597) 24) (Dyadic.ofIntWithPrec (-8004463) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17485410 24) (Dyadic.ofIntWithPrec 18097211 24)), (.Icc (Dyadic.ofIntWithPrec 6139436 24) (Dyadic.ofIntWithPrec 6697378 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8408784 24) (Dyadic.ofIntWithPrec 8825200 24)), (.Icc (Dyadic.ofIntWithPrec 337151 24) (Dyadic.ofIntWithPrec 745650 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18715197) 24) (Dyadic.ofIntWithPrec (-18613373) 24)), (.Icc (Dyadic.ofIntWithPrec (-3097472) 24) (Dyadic.ofIntWithPrec (-2990300) 24))⟩
  F := (9484895 / 8388608)
  G := (8716991 / 16777216)
  gamma := (13856519 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P089

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P113

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 113) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16622669) 24) (Dyadic.ofIntWithPrec (-16295774) 24)), (.Icc (Dyadic.ofIntWithPrec (-3384105) 24) (Dyadic.ofIntWithPrec (-3125689) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20662113 24) (Dyadic.ofIntWithPrec 21223218 24)), (.Icc (Dyadic.ofIntWithPrec 2113905 24) (Dyadic.ofIntWithPrec 2622510 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9084078 24) (Dyadic.ofIntWithPrec 9441592 24)), (.Icc (Dyadic.ofIntWithPrec 164988 24) (Dyadic.ofIntWithPrec 533745 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21052833) 24) (Dyadic.ofIntWithPrec (-20951844) 24)), (.Icc (Dyadic.ofIntWithPrec (-1806183) 24) (Dyadic.ofIntWithPrec (-1671999) 24))⟩
  F := (10565085 / 8388608)
  G := (9343537 / 16777216)
  gamma := (840387 / 1048576)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P113

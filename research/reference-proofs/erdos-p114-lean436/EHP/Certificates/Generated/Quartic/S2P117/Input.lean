module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P117

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 117) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16765261) 24) (Dyadic.ofIntWithPrec (-16453969) 24)), (.Icc (Dyadic.ofIntWithPrec (-2494016) 24) (Dyadic.ofIntWithPrec (-2245137) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21103944 24) (Dyadic.ofIntWithPrec 21637869 24)), (.Icc (Dyadic.ofIntWithPrec 1443311 24) (Dyadic.ofIntWithPrec 1937041 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9252774 24) (Dyadic.ofIntWithPrec 9590331 24)), (.Icc (Dyadic.ofIntWithPrec 97495 24) (Dyadic.ofIntWithPrec 456693 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21442949) 24) (Dyadic.ofIntWithPrec (-21344549) 24)), (.Icc (Dyadic.ofIntWithPrec (-1414041) 24) (Dyadic.ofIntWithPrec (-1275123) 24))⟩
  F := (10744761 / 8388608)
  G := (4748017 / 8388608)
  gamma := (13361997 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P117

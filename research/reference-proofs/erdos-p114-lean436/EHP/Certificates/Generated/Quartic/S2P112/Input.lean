module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P112

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 112) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16579659) 24) (Dyadic.ofIntWithPrec (-16249186) 24)), (.Icc (Dyadic.ofIntWithPrec (-3604415) 24) (Dyadic.ofIntWithPrec (-3343560) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20547770 24) (Dyadic.ofIntWithPrec 21114803 24)), (.Icc (Dyadic.ofIntWithPrec 2283061 24) (Dyadic.ofIntWithPrec 2795232 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9045015 24) (Dyadic.ofIntWithPrec 9407066 24)), (.Icc (Dyadic.ofIntWithPrec 179535 24) (Dyadic.ofIntWithPrec 550666 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20954415) 24) (Dyadic.ofIntWithPrec (-20852905) 24)), (.Icc (Dyadic.ofIntWithPrec (-1895069) 24) (Dyadic.ofIntWithPrec (-1762065) 24))⟩
  F := (21039933 / 16777216)
  G := (4654101 / 8388608)
  gamma := (420827 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P112

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P078

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 78) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13580176) 24) (Dyadic.ofIntWithPrec (-13215114) 24)), (.Icc (Dyadic.ofIntWithPrec (-10263641) 24) (Dyadic.ofIntWithPrec (-9939030) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15742933 24) (Dyadic.ofIntWithPrec 16323558 24)), (.Icc (Dyadic.ofIntWithPrec 7842000 24) (Dyadic.ofIntWithPrec 8387744 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8232444 24) (Dyadic.ofIntWithPrec 8642961 24)), (.Icc (Dyadic.ofIntWithPrec 338777 24) (Dyadic.ofIntWithPrec 744182 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17732815) 24) (Dyadic.ofIntWithPrec (-17637070) 24)), (.Icc (Dyadic.ofIntWithPrec (-3220025) 24) (Dyadic.ofIntWithPrec (-3123710) 24))⟩
  F := (9011399 / 8388608)
  G := (1066931 / 2097152)
  gamma := (13998911 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P078

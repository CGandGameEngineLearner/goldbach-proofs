module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P125

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 125) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16905194) 24) (Dyadic.ofIntWithPrec (-16630468) 24)), (.Icc (Dyadic.ofIntWithPrec (-683652) 24) (Dyadic.ofIntWithPrec (-451982) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21916177 24) (Dyadic.ofIntWithPrec 22379428 24)), (.Icc (Dyadic.ofIntWithPrec 153790 24) (Dyadic.ofIntWithPrec 616945 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9658760 24) (Dyadic.ofIntWithPrec 9947943 24)), (.Icc (Dyadic.ofIntWithPrec (-91218) 24) (Dyadic.ofIntWithPrec 249983 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22192287) 24) (Dyadic.ofIntWithPrec (-22101685) 24)), (.Icc (Dyadic.ofIntWithPrec (-438294) 24) (Dyadic.ofIntWithPrec (-289897) 24))⟩
  F := (22196615 / 16777216)
  G := (616543 / 1048576)
  gamma := (6588989 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P125

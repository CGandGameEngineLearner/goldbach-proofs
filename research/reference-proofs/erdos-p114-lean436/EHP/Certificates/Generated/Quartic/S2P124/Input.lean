module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P124

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 124) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16898475) 24) (Dyadic.ofIntWithPrec (-16618847) 24)), (.Icc (Dyadic.ofIntWithPrec (-911306) 24) (Dyadic.ofIntWithPrec (-677667) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21819573 24) (Dyadic.ofIntWithPrec 22292811 24)), (.Icc (Dyadic.ofIntWithPrec 309641 24) (Dyadic.ofIntWithPrec 776543 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9602408 24) (Dyadic.ofIntWithPrec 9898234 24)), (.Icc (Dyadic.ofIntWithPrec (-63081) 24) (Dyadic.ofIntWithPrec 280195 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22101825) 24) (Dyadic.ofIntWithPrec (-22010044) 24)), (.Icc (Dyadic.ofIntWithPrec (-575236) 24) (Dyadic.ofIntWithPrec (-428022) 24))⟩
  F := (22109309 / 16777216)
  G := (1226657 / 2097152)
  gamma := (13202159 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P124

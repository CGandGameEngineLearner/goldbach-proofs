module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P075

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 75) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13193604) 24) (Dyadic.ofIntWithPrec (-12833064) 24)), (.Icc (Dyadic.ofIntWithPrec (-10754717) 24) (Dyadic.ofIntWithPrec (-10428939) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15239466 24) (Dyadic.ofIntWithPrec 15807260 24)), (.Icc (Dyadic.ofIntWithPrec 8280474 24) (Dyadic.ofIntWithPrec 8818711 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8194456 24) (Dyadic.ofIntWithPrec 8600160 24)), (.Icc (Dyadic.ofIntWithPrec 334585 24) (Dyadic.ofIntWithPrec 736235 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17480755) 24) (Dyadic.ofIntWithPrec (-17387196) 24)), (.Icc (Dyadic.ofIntWithPrec (-3214191) 24) (Dyadic.ofIntWithPrec (-3120618) 24))⟩
  F := (4443449 / 4194304)
  G := (8493437 / 16777216)
  gamma := (14033547 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P075

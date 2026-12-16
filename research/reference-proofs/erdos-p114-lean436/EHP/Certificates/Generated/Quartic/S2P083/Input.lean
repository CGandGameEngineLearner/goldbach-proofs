module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P083

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 83) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14186517) 24) (Dyadic.ofIntWithPrec (-13816255) 24)), (.Icc (Dyadic.ofIntWithPrec (-9406515) 24) (Dyadic.ofIntWithPrec (-9086089) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16555684 24) (Dyadic.ofIntWithPrec 17153850 24)), (.Icc (Dyadic.ofIntWithPrec 7085415 24) (Dyadic.ofIntWithPrec 7639717 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8304876 24) (Dyadic.ofIntWithPrec 8720432 24)), (.Icc (Dyadic.ofIntWithPrec 341739 24) (Dyadic.ofIntWithPrec 750615 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18168696) 24) (Dyadic.ofIntWithPrec (-18069788) 24)), (.Icc (Dyadic.ofIntWithPrec (-3193894) 24) (Dyadic.ofIntWithPrec (-3092796) 24))⟩
  F := (18447289 / 16777216)
  G := (1076523 / 2097152)
  gamma := (13937287 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P083

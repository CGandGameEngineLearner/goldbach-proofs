module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P110

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 110) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16484968) 24) (Dyadic.ofIntWithPrec (-16147749) 24)), (.Icc (Dyadic.ofIntWithPrec (-4042019) 24) (Dyadic.ofIntWithPrec (-3776249) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20314365 24) (Dyadic.ofIntWithPrec 20892210 24)), (.Icc (Dyadic.ofIntWithPrec 2622522 24) (Dyadic.ofIntWithPrec 3141581 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8970362 24) (Dyadic.ofIntWithPrec 9340939 24)), (.Icc (Dyadic.ofIntWithPrec 206103 24) (Dyadic.ofIntWithPrec 581913 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20756915) 24) (Dyadic.ofIntWithPrec (-20654507) 24)), (.Icc (Dyadic.ofIntWithPrec (-2062364) 24) (Dyadic.ofIntWithPrec (-1931712) 24))⟩
  F := (20859119 / 16777216)
  G := (2310147 / 4194304)
  gamma := (13506101 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P110

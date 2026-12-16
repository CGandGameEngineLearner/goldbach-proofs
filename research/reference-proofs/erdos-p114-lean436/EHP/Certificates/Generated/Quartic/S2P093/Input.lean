module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P093

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 93) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15243029) 24) (Dyadic.ofIntWithPrec (-14872357) 24)), (.Icc (Dyadic.ofIntWithPrec (-7554661) 24) (Dyadic.ofIntWithPrec (-7249715) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18076344 24) (Dyadic.ofIntWithPrec 18692080 24)), (.Icc (Dyadic.ofIntWithPrec 5489094 24) (Dyadic.ofIntWithPrec 6045490 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8489821 24) (Dyadic.ofIntWithPrec 8903503 24)), (.Icc (Dyadic.ofIntWithPrec 327950 24) (Dyadic.ofIntWithPrec 733598 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19091741) 24) (Dyadic.ofIntWithPrec (-18988570) 24)), (.Icc (Dyadic.ofIntWithPrec (-2989568) 24) (Dyadic.ofIntWithPrec (-2878163) 24))⟩
  F := (19324391 / 16777216)
  G := (549741 / 1048576)
  gamma := (6899131 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P093

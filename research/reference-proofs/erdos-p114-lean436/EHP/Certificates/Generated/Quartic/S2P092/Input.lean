module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P092

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 92) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15147403) 24) (Dyadic.ofIntWithPrec (-14776127) 24)), (.Icc (Dyadic.ofIntWithPrec (-7747699) 24) (Dyadic.ofIntWithPrec (-7440847) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17930829 24) (Dyadic.ofIntWithPrec 18545996 24)), (.Icc (Dyadic.ofIntWithPrec 5652985 24) (Dyadic.ofIntWithPrec 6210059 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8468606 24) (Dyadic.ofIntWithPrec 8883225 24)), (.Icc (Dyadic.ofIntWithPrec 330774 24) (Dyadic.ofIntWithPrec 737319 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18996792) 24) (Dyadic.ofIntWithPrec (-18893910) 24)), (.Icc (Dyadic.ofIntWithPrec (-3020017) 24) (Dyadic.ofIntWithPrec (-2909684) 24))⟩
  F := (19235347 / 16777216)
  G := (4387699 / 8388608)
  gamma := (6906585 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P092

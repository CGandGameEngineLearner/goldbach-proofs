module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P086

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 86) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14526205) 24) (Dyadic.ofIntWithPrec (-14154355) 24)), (.Icc (Dyadic.ofIntWithPrec (-8869715) 24) (Dyadic.ofIntWithPrec (-8553026) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17026918 24) (Dyadic.ofIntWithPrec 17632994 24)), (.Icc (Dyadic.ofIntWithPrec 6617236 24) (Dyadic.ofIntWithPrec 7174262 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8354347 24) (Dyadic.ofIntWithPrec 8771061 24)), (.Icc (Dyadic.ofIntWithPrec 340688 24) (Dyadic.ofIntWithPrec 749982 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18438974) 24) (Dyadic.ofIntWithPrec (-18338480) 24)), (.Icc (Dyadic.ofIntWithPrec (-3155041) 24) (Dyadic.ofIntWithPrec (-3050949) 24))⟩
  F := (18706951 / 16777216)
  G := (4331355 / 8388608)
  gamma := (13897865 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P086

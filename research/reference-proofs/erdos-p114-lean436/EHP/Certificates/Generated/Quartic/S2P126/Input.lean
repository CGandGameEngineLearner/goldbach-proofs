module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P126

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 126) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16908810) 24) (Dyadic.ofIntWithPrec (-16639064) 24)), (.Icc (Dyadic.ofIntWithPrec (-455830) 24) (Dyadic.ofIntWithPrec (-226066) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 22011467 24) (Dyadic.ofIntWithPrec 22464413 24)), (.Icc (Dyadic.ofIntWithPrec (-123) 24) (Dyadic.ofIntWithPrec 459341 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9716870 24) (Dyadic.ofIntWithPrec 9999245 24)), (.Icc (Dyadic.ofIntWithPrec (-120819) 24) (Dyadic.ofIntWithPrec 218376 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22281584) 24) (Dyadic.ofIntWithPrec (-22192221) 24)), (.Icc (Dyadic.ofIntWithPrec (-296830) 24) (Dyadic.ofIntWithPrec (-147250) 24))⟩
  F := (22283561 / 16777216)
  G := (2479459 / 4194304)
  gamma := (3288363 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P126

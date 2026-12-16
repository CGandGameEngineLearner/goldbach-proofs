module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P088

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 88) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14742099) 24) (Dyadic.ofIntWithPrec (-14369871) 24)), (.Icc (Dyadic.ofIntWithPrec (-8502751) 24) (Dyadic.ofIntWithPrec (-8189013) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17334016 24) (Dyadic.ofIntWithPrec 17944162 24)), (.Icc (Dyadic.ofIntWithPrec 6299714 24) (Dyadic.ofIntWithPrec 6857551 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8390062 24) (Dyadic.ofIntWithPrec 8806741 24)), (.Icc (Dyadic.ofIntWithPrec 338627 24) (Dyadic.ofIntWithPrec 747523 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18622496) 24) (Dyadic.ofIntWithPrec (-18521086) 24)), (.Icc (Dyadic.ofIntWithPrec (-3118812) 24) (Dyadic.ofIntWithPrec (-3012676) 24))⟩
  F := (4720463 / 4194304)
  G := (4349229 / 8388608)
  gamma := (13870519 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P088

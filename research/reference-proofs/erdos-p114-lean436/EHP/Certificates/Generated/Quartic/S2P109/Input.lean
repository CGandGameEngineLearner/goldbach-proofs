module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P109

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 109) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16433338) 24) (Dyadic.ofIntWithPrec (-16092956) 24)), (.Icc (Dyadic.ofIntWithPrec (-4259218) 24) (Dyadic.ofIntWithPrec (-3990980) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20195294 24) (Dyadic.ofIntWithPrec 20778025 24)), (.Icc (Dyadic.ofIntWithPrec 2792654 24) (Dyadic.ofIntWithPrec 3315016 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8934702 24) (Dyadic.ofIntWithPrec 9309267 24)), (.Icc (Dyadic.ofIntWithPrec 218192 24) (Dyadic.ofIntWithPrec 596296 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20657939) 24) (Dyadic.ofIntWithPrec (-20555153) 24)), (.Icc (Dyadic.ofIntWithPrec (-2140910) 24) (Dyadic.ofIntWithPrec (-2011431) 24))⟩
  F := (5192145 / 4194304)
  G := (4604117 / 8388608)
  gamma := (6762737 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P109

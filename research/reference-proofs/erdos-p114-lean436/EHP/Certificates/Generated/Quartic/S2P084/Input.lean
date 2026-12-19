module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P084

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 84) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14301818) 24) (Dyadic.ofIntWithPrec (-13930894) 24)), (.Icc (Dyadic.ofIntWithPrec (-9229425) 24) (Dyadic.ofIntWithPrec (-8910149) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16714156 24) (Dyadic.ofIntWithPrec 17315191 24)), (.Icc (Dyadic.ofIntWithPrec 6930480 24) (Dyadic.ofIntWithPrec 7485892 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8320839 24) (Dyadic.ofIntWithPrec 8736939 24)), (.Icc (Dyadic.ofIntWithPrec 341645 24) (Dyadic.ofIntWithPrec 750797 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18258095) 24) (Dyadic.ofIntWithPrec (-18158631) 24)), (.Icc (Dyadic.ofIntWithPrec (-3182953) 24) (Dyadic.ofIntWithPrec (-3080867) 24))⟩
  F := (9266731 / 8388608)
  G := (4314315 / 8388608)
  gamma := (13924355 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P084

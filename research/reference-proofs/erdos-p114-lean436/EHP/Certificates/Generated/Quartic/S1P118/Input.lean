module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P118

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 118) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17004686) 24) (Dyadic.ofIntWithPrec (-16552789) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 23725425 24) (Dyadic.ofIntWithPrec 24574293 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10689602 24) (Dyadic.ofIntWithPrec 11233647 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-24245569) 24) (Dyadic.ofIntWithPrec (-24047096) 24)), (.singleton 0)⟩
  F := (24245569 / 16777216)
  G := (11083377 / 16777216)
  gamma := (12662643 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P118

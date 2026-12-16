module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P113

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 113) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16987665) 24) (Dyadic.ofIntWithPrec (-16569374) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 24750788 24) (Dyadic.ofIntWithPrec 25587363 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11147155 24) (Dyadic.ofIntWithPrec 11687906 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-25270382) 24) (Dyadic.ofIntWithPrec (-25061251) 24)), (.singleton 0)⟩
  F := (12635191 / 8388608)
  G := (5771557 / 8388608)
  gamma := (6230369 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P113

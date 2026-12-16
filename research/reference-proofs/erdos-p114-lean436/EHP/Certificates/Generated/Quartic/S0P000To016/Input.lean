module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P000To016

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 0 16) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 15938170 24) (Dyadic.ofIntWithPrec 17660432 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-59547094) 24) (Dyadic.ofIntWithPrec (-50053558) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 4517741 24) (Dyadic.ofIntWithPrec 10118533 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-56569093) 24) (Dyadic.ofIntWithPrec (-52688558) 24)), (.singleton 0)⟩
  F := (56569093 / 16777216)
  G := (9612497 / 16777216)
  gamma := (5136569 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P000To016
